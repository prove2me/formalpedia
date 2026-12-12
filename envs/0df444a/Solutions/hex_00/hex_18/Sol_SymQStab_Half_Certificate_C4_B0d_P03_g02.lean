-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:24:20.883819+00:00
-- url     : https://prove2.me/submissions/f4a16a2c-d145-4ec1-8987-9b0ae87ca28d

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

private theorem c4_B0d_sub_66_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10539411 10539411) (.lf 11655967 12116368)) (.spT (.lf 10523049 10523049) (.lf 11638909 12104996))) (.spC (.lf 16978210 17662009) (.lf 16945050 17637138))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_66_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10506761 10506761) (.lf 11627637 12088255)) (.spT (.lf 10490547 10490547) (.lf 11610612 12071231))) (.spC (.lf 16945211 17628792) (.lf 16920389 17603970))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_66_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22715582 22715582) (.lf 24888485 25935164)) (.spT (.lf 22694342 22694342) (.lf 24864133 25922988))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_66_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10474406 10474406) (.lf 11593621 12054918)) (.spT (.lf 10458337 10458337) (.lf 11582294 12043591))) (.spC (.lf 16903889 17595972) (.spT (.lf 15884932 15884932) (.lf 16895631 17579456)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_66_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10442341 10442341) (.lf 11565846 12021634)) (.spT (.lf 10426416 10426416) (.lf 13142222 13142222))) (.spC (.spT (.lf 15871445 15871445) (.lf 16879180 17565529)) (.spT (.lf 15858028 15858028) (.lf 16862680 17549029)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_66_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22673374 22673374) (.lf 24864228 25898289)) (.spT (.lf 22652676 22652676) (.lf 24839922 25873984))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_66_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10410562 10410562) (.lf 13127621 13127621)) (.spT (.lf 10394779 10394779) (.lf 13113089 13113089))) (.spC (.spT (.lf 15844680 15844680) (.lf 16854438 17538520)) (.spT (.lf 15831400 15831400) (.lf 16846212 17530295)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_66_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10379066 10379066) (.lf 13098627 13098627)) (.spT (.lf 10363422 10363422) (.lf 13084233 13084233))) (.spC (.spT (.lf 15818188 15818188) (.lf 16829797 17515018)) (.spT (.lf 15805043 15805043) (.lf 16821584 17498590)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_66_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22632243 22632243) (.lf 24815664 25855905)) (.spT (.lf 22612072 22612072) (.lf 24803547 25843788))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_66_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10347848 10347848) (.lf 13069907 13069907)) (.spT (.lf 10332343 10332343) (.lf 13055649 13055649))) (.spC (.spT (.lf 15791966 15791966) (.lf 16805148 17487945)) (.spT (.lf 15778955 15778955) (.lf 16796955 17471558)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_66_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10316906 10316906) (.lf 13041458 13041458)) (.spT (.lf 10301537 10301537) (.lf 13027335 13027335))) (.spC (.spT (.lf 15766011 15766011) (.lf 16780531 17463154)) (.spT (.lf 15753132 15753132) (.lf 16772350 17446791)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_66_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22592159 22592159) (.lf 24791430 25821713)) (.spT (.lf 22572500 22572500) (.lf 24767244 25797526))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_66 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10539411 10539411) (.lf 11655967 12116368)) (.spT (.lf 10523049 10523049) (.lf 11638909 12104996))) (.spC (.lf 16978210 17662009) (.lf 16945050 17637138))) (.spT (.spC (.spT (.lf 10506761 10506761) (.lf 11627637 12088255)) (.spT (.lf 10490547 10490547) (.lf 11610612 12071231))) (.spC (.lf 16945211 17628792) (.lf 16920389 17603970)))) (.spC (.spT (.lf 22715582 22715582) (.lf 24888485 25935164)) (.spT (.lf 22694342 22694342) (.lf 24864133 25922988)))) (.spT (.spC (.spT (.spC (.spT (.lf 10474406 10474406) (.lf 11593621 12054918)) (.spT (.lf 10458337 10458337) (.lf 11582294 12043591))) (.spC (.lf 16903889 17595972) (.spT (.lf 15884932 15884932) (.lf 16895631 17579456)))) (.spT (.spC (.spT (.lf 10442341 10442341) (.lf 11565846 12021634)) (.spT (.lf 10426416 10426416) (.lf 13142222 13142222))) (.spC (.spT (.lf 15871445 15871445) (.lf 16879180 17565529)) (.spT (.lf 15858028 15858028) (.lf 16862680 17549029))))) (.spC (.spT (.lf 22673374 22673374) (.lf 24864228 25898289)) (.spT (.lf 22652676 22652676) (.lf 24839922 25873984))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10410562 10410562) (.lf 13127621 13127621)) (.spT (.lf 10394779 10394779) (.lf 13113089 13113089))) (.spC (.spT (.lf 15844680 15844680) (.lf 16854438 17538520)) (.spT (.lf 15831400 15831400) (.lf 16846212 17530295)))) (.spT (.spC (.spT (.lf 10379066 10379066) (.lf 13098627 13098627)) (.spT (.lf 10363422 10363422) (.lf 13084233 13084233))) (.spC (.spT (.lf 15818188 15818188) (.lf 16829797 17515018)) (.spT (.lf 15805043 15805043) (.lf 16821584 17498590))))) (.spC (.spT (.lf 22632243 22632243) (.lf 24815664 25855905)) (.spT (.lf 22612072 22612072) (.lf 24803547 25843788)))) (.spT (.spC (.spT (.spC (.spT (.lf 10347848 10347848) (.lf 13069907 13069907)) (.spT (.lf 10332343 10332343) (.lf 13055649 13055649))) (.spC (.spT (.lf 15791966 15791966) (.lf 16805148 17487945)) (.spT (.lf 15778955 15778955) (.lf 16796955 17471558)))) (.spT (.spC (.spT (.lf 10316906 10316906) (.lf 13041458 13041458)) (.spT (.lf 10301537 10301537) (.lf 13027335 13027335))) (.spC (.spT (.lf 15766011 15766011) (.lf 16780531 17463154)) (.spT (.lf 15753132 15753132) (.lf 16772350 17446791))))) (.spC (.spT (.lf 22592159 22592159) (.lf 24791430 25821713)) (.spT (.lf 22572500 22572500) (.lf 24767244 25797526)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩) (by decide +kernel) c4_B0d_sub_66_p0 c4_B0d_sub_66_p1) c4_B0d_sub_66_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩) (by decide +kernel) c4_B0d_sub_66_p3 c4_B0d_sub_66_p4) c4_B0d_sub_66_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩) (by decide +kernel) c4_B0d_sub_66_p6 c4_B0d_sub_66_p7) c4_B0d_sub_66_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩) (by decide +kernel) c4_B0d_sub_66_p9 c4_B0d_sub_66_p10) c4_B0d_sub_66_p11)))

private theorem c4_B0d_sub_67_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10286236 10286236) (.lf 13013277 13013277)) (.spT (.lf 10271001 10271001) (.lf 12999286 12999286))) (.spC (.spT (.lf 15740318 15740318) (.lf 16756926 17436902)) (.spT (.lf 15727570 15727570) (.lf 16748755 17420562)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_67_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10255833 10255833) (.lf 12985359 12985359)) (.spT (.lf 10240732 10240732) (.lf 12971499 12971499))) (.spC (.spT (.lf 15714886 15714886) (.lf 16732319 17403032)) (.spT (.lf 15702265 15702265) (.lf 16732319 17403032)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_67_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22553093 22553093) (.lf 24744455 25788703)) (.spT (.lf 22533934 22533934) (.lf 24744455 25764562))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_67_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10225696 10225696) (.lf 12957702 12957702)) (.spT (.lf 10210725 10210725) (.lf 12943970 12943970))) (.spC (.spT (.lf 15689709 15689709) (.lf 16714363 17386257)) (.spT (.lf 15677216 15677216) (.lf 16698088 17369982)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_67_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10195819 10195819) (.lf 12930302 12930302)) (.spT (.lf 10180978 10180978) (.lf 12916697 12916697))) (.spC (.spT (.lf 15664785 15664785) (.lf 16690093 17361762)) (.spT (.lf 15652417 15652417) (.lf 16681971 17353641)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_67_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22515019 22515019) (.lf 24732314 25751970)) (.spT (.lf 22496346 22496346) (.lf 24708221 25739923))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_67_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10166201 10166201) (.lf 12903156 12903156)) (.spT (.lf 10151487 10151487) (.lf 12889677 12889677))) (.spC (.spT (.lf 15640111 15640111) (.lf 16671658 17333555)) (.spT (.lf 15627866 15627866) (.lf 16655393 17325423)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_67_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10136837 10136837) (.lf 12876260 12876260)) (.spT (.lf 10122249 10122249) (.lf 12862905 12862905))) (.spC (.spT (.lf 15615682 15615682) (.lf 16639286 17309104)) (.spT (.lf 15603560 15603560) (.lf 16639286 17300987)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_67_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22477911 22477911) (.lf 24702423 25730011)) (.spT (.lf 22459711 22459711) (.lf 24678229 25705816))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_67_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10107724 10107724) (.lf 12849611 12849611)) (.spT (.lf 10093261 10093261) (.lf 12836378 12836378))) (.spC (.spT (.lf 15591497 15591497) (.lf 16622974 17293124)) (.spT (.lf 15579495 15579495) (.lf 16614865 17276906)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_67_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10078860 10078860) (.lf 12823206 12823206)) (.spT (.lf 10064520 10064520) (.lf 12810094 12810094))) (.spC (.spT (.lf 15567552 15567552) (.lf 16606851 17267345)) (.spT (.lf 15555669 15555669) (.lf 16590665 17251158)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_67_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22441743 22441743) (.lf 24671892 25683748)) (.spT (.lf 22424005 22424005) (.lf 24647892 25671748))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_67 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10286236 10286236) (.lf 13013277 13013277)) (.spT (.lf 10271001 10271001) (.lf 12999286 12999286))) (.spC (.spT (.lf 15740318 15740318) (.lf 16756926 17436902)) (.spT (.lf 15727570 15727570) (.lf 16748755 17420562)))) (.spT (.spC (.spT (.lf 10255833 10255833) (.lf 12985359 12985359)) (.spT (.lf 10240732 10240732) (.lf 12971499 12971499))) (.spC (.spT (.lf 15714886 15714886) (.lf 16732319 17403032)) (.spT (.lf 15702265 15702265) (.lf 16732319 17403032))))) (.spC (.spT (.lf 22553093 22553093) (.lf 24744455 25788703)) (.spT (.lf 22533934 22533934) (.lf 24744455 25764562)))) (.spT (.spC (.spT (.spC (.spT (.lf 10225696 10225696) (.lf 12957702 12957702)) (.spT (.lf 10210725 10210725) (.lf 12943970 12943970))) (.spC (.spT (.lf 15689709 15689709) (.lf 16714363 17386257)) (.spT (.lf 15677216 15677216) (.lf 16698088 17369982)))) (.spT (.spC (.spT (.lf 10195819 10195819) (.lf 12930302 12930302)) (.spT (.lf 10180978 10180978) (.lf 12916697 12916697))) (.spC (.spT (.lf 15664785 15664785) (.lf 16690093 17361762)) (.spT (.lf 15652417 15652417) (.lf 16681971 17353641))))) (.spC (.spT (.lf 22515019 22515019) (.lf 24732314 25751970)) (.spT (.lf 22496346 22496346) (.lf 24708221 25739923))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10166201 10166201) (.lf 12903156 12903156)) (.spT (.lf 10151487 10151487) (.lf 12889677 12889677))) (.spC (.spT (.lf 15640111 15640111) (.lf 16671658 17333555)) (.spT (.lf 15627866 15627866) (.lf 16655393 17325423)))) (.spT (.spC (.spT (.lf 10136837 10136837) (.lf 12876260 12876260)) (.spT (.lf 10122249 10122249) (.lf 12862905 12862905))) (.spC (.spT (.lf 15615682 15615682) (.lf 16639286 17309104)) (.spT (.lf 15603560 15603560) (.lf 16639286 17300987))))) (.spC (.spT (.lf 22477911 22477911) (.lf 24702423 25730011)) (.spT (.lf 22459711 22459711) (.lf 24678229 25705816)))) (.spT (.spC (.spT (.spC (.spT (.lf 10107724 10107724) (.lf 12849611 12849611)) (.spT (.lf 10093261 10093261) (.lf 12836378 12836378))) (.spC (.spT (.lf 15591497 15591497) (.lf 16622974 17293124)) (.spT (.lf 15579495 15579495) (.lf 16614865 17276906)))) (.spT (.spC (.spT (.lf 10078860 10078860) (.lf 12823206 12823206)) (.spT (.lf 10064520 10064520) (.lf 12810094 12810094))) (.spC (.spT (.lf 15567552 15567552) (.lf 16606851 17267345)) (.spT (.lf 15555669 15555669) (.lf 16590665 17251158))))) (.spC (.spT (.lf 22441743 22441743) (.lf 24671892 25683748)) (.spT (.lf 22424005 22424005) (.lf 24647892 25671748)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩) (by decide +kernel) c4_B0d_sub_67_p0 c4_B0d_sub_67_p1) c4_B0d_sub_67_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩) (by decide +kernel) c4_B0d_sub_67_p3 c4_B0d_sub_67_p4) c4_B0d_sub_67_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩) (by decide +kernel) c4_B0d_sub_67_p6 c4_B0d_sub_67_p7) c4_B0d_sub_67_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩) (by decide +kernel) c4_B0d_sub_67_p9 c4_B0d_sub_67_p10) c4_B0d_sub_67_p11)))

private theorem c4_B0d_sub_68_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10050241 10050241) (.lf 12797042 12797042)) (.spT (.lf 10036022 10036022) (.lf 12784050 12784050))) (.spC (.spT (.lf 15543844 15543844) (.lf 16582500 17239305)) (.spT (.lf 15532078 15532078) (.lf 16566338 17231224)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_68_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10021863 10021863) (.lf 12771117 12771117)) (.spT (.lf 10007765 10007765) (.lf 12758242 12758242))) (.spC (.spT (.lf 15520370 15520370) (.lf 16564042 17220636)) (.spT (.lf 15508720 15508720) (.lf 16547859 17204452)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_68_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22406492 22406492) (.lf 24642302 25650608)) (.spT (.lf 22389202 22389202) (.lf 24618214 25626520))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_68_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9993725 9993725) (.lf 12745426 12745426)) (.spT (.lf 9979745 9979745) (.lf 12732668 12732668))) (.spC (.spT (.lf 15497127 15497127) (.lf 16539798 17193985)) (.spT (.lf 15485591 15485591) (.lf 16531722 17185909)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_68_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9965823 9965823) (.lf 12719968 12719968)) (.spT (.lf 9951959 9951959) (.lf 12707324 12707324))) (.spC (.spT (.lf 15474112 15474112) (.lf 16515617 17170910)) (.spT (.lf 15462689 15462689) (.lf 16507557 17162850)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_68_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22372133 22372133) (.lf 24618261 25616730)) (.spT (.lf 22355281 22355281) (.lf 24594219 25616730))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_68_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9938154 9938154) (.lf 12694738 12694738)) (.spT (.lf 9924406 9924406) (.lf 12682208 12682208))) (.spC (.spT (.lf 15451322 15451322) (.lf 16499481 17147054)) (.spT (.lf 15440011 15440011) (.lf 16483376 17139002)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_68_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9910715 9910715) (.lf 12669735 12669735)) (.spT (.lf 9897081 9897081) (.lf 12657317 12657317))) (.spC (.spT (.lf 15428755 15428755) (.lf 16475324 17130723)) (.spT (.lf 15417554 15417554) (.lf 16467287 17114650)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_68_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22338644 22338644) (.lf 24594208 25592227)) (.spT (.lf 22322219 22322219) (.lf 24570213 25568233))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_68_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9883503 9883503) (.lf 12644955 12644955)) (.spT (.lf 9869982 9869982) (.lf 12632649 12632649))) (.spC (.spT (.lf 15406407 15406407) (.lf 16456656 17108176)) (.spT (.lf 15395315 15395315) (.lf 16448613 17092089)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_68_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9856517 9856517) (.lf 12620397 12620397)) (.spT (.lf 9843107 9843107) (.lf 12608199 12608199))) (.spC (.spT (.lf 15384277 15384277) (.lf 16435120 17089233)) (.spT (.lf 15373292 15373292) (.lf 16427103 17073199)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_68_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22306003 22306003) (.lf 24558198 25558505)) (.spT (.lf 22289994 22289994) (.lf 24546219 25546526))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_68 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10050241 10050241) (.lf 12797042 12797042)) (.spT (.lf 10036022 10036022) (.lf 12784050 12784050))) (.spC (.spT (.lf 15543844 15543844) (.lf 16582500 17239305)) (.spT (.lf 15532078 15532078) (.lf 16566338 17231224)))) (.spT (.spC (.spT (.lf 10021863 10021863) (.lf 12771117 12771117)) (.spT (.lf 10007765 10007765) (.lf 12758242 12758242))) (.spC (.spT (.lf 15520370 15520370) (.lf 16564042 17220636)) (.spT (.lf 15508720 15508720) (.lf 16547859 17204452))))) (.spC (.spT (.lf 22406492 22406492) (.lf 24642302 25650608)) (.spT (.lf 22389202 22389202) (.lf 24618214 25626520)))) (.spT (.spC (.spT (.spC (.spT (.lf 9993725 9993725) (.lf 12745426 12745426)) (.spT (.lf 9979745 9979745) (.lf 12732668 12732668))) (.spC (.spT (.lf 15497127 15497127) (.lf 16539798 17193985)) (.spT (.lf 15485591 15485591) (.lf 16531722 17185909)))) (.spT (.spC (.spT (.lf 9965823 9965823) (.lf 12719968 12719968)) (.spT (.lf 9951959 9951959) (.lf 12707324 12707324))) (.spC (.spT (.lf 15474112 15474112) (.lf 16515617 17170910)) (.spT (.lf 15462689 15462689) (.lf 16507557 17162850))))) (.spC (.spT (.lf 22372133 22372133) (.lf 24618261 25616730)) (.spT (.lf 22355281 22355281) (.lf 24594219 25616730))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9938154 9938154) (.lf 12694738 12694738)) (.spT (.lf 9924406 9924406) (.lf 12682208 12682208))) (.spC (.spT (.lf 15451322 15451322) (.lf 16499481 17147054)) (.spT (.lf 15440011 15440011) (.lf 16483376 17139002)))) (.spT (.spC (.spT (.lf 9910715 9910715) (.lf 12669735 12669735)) (.spT (.lf 9897081 9897081) (.lf 12657317 12657317))) (.spC (.spT (.lf 15428755 15428755) (.lf 16475324 17130723)) (.spT (.lf 15417554 15417554) (.lf 16467287 17114650))))) (.spC (.spT (.lf 22338644 22338644) (.lf 24594208 25592227)) (.spT (.lf 22322219 22322219) (.lf 24570213 25568233)))) (.spT (.spC (.spT (.spC (.spT (.lf 9883503 9883503) (.lf 12644955 12644955)) (.spT (.lf 9869982 9869982) (.lf 12632649 12632649))) (.spC (.spT (.lf 15406407 15406407) (.lf 16456656 17108176)) (.spT (.lf 15395315 15395315) (.lf 16448613 17092089)))) (.spT (.spC (.spT (.lf 9856517 9856517) (.lf 12620397 12620397)) (.spT (.lf 9843107 9843107) (.lf 12608199 12608199))) (.spC (.spT (.lf 15384277 15384277) (.lf 16435120 17089233)) (.spT (.lf 15373292 15373292) (.lf 16427103 17073199))))) (.spC (.spT (.lf 22306003 22306003) (.lf 24558198 25558505)) (.spT (.lf 22289994 22289994) (.lf 24546219 25546526)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩) (by decide +kernel) c4_B0d_sub_68_p0 c4_B0d_sub_68_p1) c4_B0d_sub_68_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩) (by decide +kernel) c4_B0d_sub_68_p3 c4_B0d_sub_68_p4) c4_B0d_sub_68_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩) (by decide +kernel) c4_B0d_sub_68_p6 c4_B0d_sub_68_p7) c4_B0d_sub_68_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩) (by decide +kernel) c4_B0d_sub_68_p9 c4_B0d_sub_68_p10) c4_B0d_sub_68_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10539411 10539411) (.lf 11655967 12116368)) (.spT (.lf 10523049 10523049) (.lf 11638909 12104996))) (.spC (.lf 16978210 17662009) (.lf 16945050 17637138))) (.spT (.spC (.spT (.lf 10506761 10506761) (.lf 11627637 12088255)) (.spT (.lf 10490547 10490547) (.lf 11610612 12071231))) (.spC (.lf 16945211 17628792) (.lf 16920389 17603970)))) (.spC (.spT (.lf 22715582 22715582) (.lf 24888485 25935164)) (.spT (.lf 22694342 22694342) (.lf 24864133 25922988)))) (.spT (.spC (.spT (.spC (.spT (.lf 10474406 10474406) (.lf 11593621 12054918)) (.spT (.lf 10458337 10458337) (.lf 11582294 12043591))) (.spC (.lf 16903889 17595972) (.spT (.lf 15884932 15884932) (.lf 16895631 17579456)))) (.spT (.spC (.spT (.lf 10442341 10442341) (.lf 11565846 12021634)) (.spT (.lf 10426416 10426416) (.lf 13142222 13142222))) (.spC (.spT (.lf 15871445 15871445) (.lf 16879180 17565529)) (.spT (.lf 15858028 15858028) (.lf 16862680 17549029))))) (.spC (.spT (.lf 22673374 22673374) (.lf 24864228 25898289)) (.spT (.lf 22652676 22652676) (.lf 24839922 25873984))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10410562 10410562) (.lf 13127621 13127621)) (.spT (.lf 10394779 10394779) (.lf 13113089 13113089))) (.spC (.spT (.lf 15844680 15844680) (.lf 16854438 17538520)) (.spT (.lf 15831400 15831400) (.lf 16846212 17530295)))) (.spT (.spC (.spT (.lf 10379066 10379066) (.lf 13098627 13098627)) (.spT (.lf 10363422 10363422) (.lf 13084233 13084233))) (.spC (.spT (.lf 15818188 15818188) (.lf 16829797 17515018)) (.spT (.lf 15805043 15805043) (.lf 16821584 17498590))))) (.spC (.spT (.lf 22632243 22632243) (.lf 24815664 25855905)) (.spT (.lf 22612072 22612072) (.lf 24803547 25843788)))) (.spT (.spC (.spT (.spC (.spT (.lf 10347848 10347848) (.lf 13069907 13069907)) (.spT (.lf 10332343 10332343) (.lf 13055649 13055649))) (.spC (.spT (.lf 15791966 15791966) (.lf 16805148 17487945)) (.spT (.lf 15778955 15778955) (.lf 16796955 17471558)))) (.spT (.spC (.spT (.lf 10316906 10316906) (.lf 13041458 13041458)) (.spT (.lf 10301537 10301537) (.lf 13027335 13027335))) (.spC (.spT (.lf 15766011 15766011) (.lf 16780531 17463154)) (.spT (.lf 15753132 15753132) (.lf 16772350 17446791))))) (.spC (.spT (.lf 22592159 22592159) (.lf 24791430 25821713)) (.spT (.lf 22572500 22572500) (.lf 24767244 25797526)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10286236 10286236) (.lf 13013277 13013277)) (.spT (.lf 10271001 10271001) (.lf 12999286 12999286))) (.spC (.spT (.lf 15740318 15740318) (.lf 16756926 17436902)) (.spT (.lf 15727570 15727570) (.lf 16748755 17420562)))) (.spT (.spC (.spT (.lf 10255833 10255833) (.lf 12985359 12985359)) (.spT (.lf 10240732 10240732) (.lf 12971499 12971499))) (.spC (.spT (.lf 15714886 15714886) (.lf 16732319 17403032)) (.spT (.lf 15702265 15702265) (.lf 16732319 17403032))))) (.spC (.spT (.lf 22553093 22553093) (.lf 24744455 25788703)) (.spT (.lf 22533934 22533934) (.lf 24744455 25764562)))) (.spT (.spC (.spT (.spC (.spT (.lf 10225696 10225696) (.lf 12957702 12957702)) (.spT (.lf 10210725 10210725) (.lf 12943970 12943970))) (.spC (.spT (.lf 15689709 15689709) (.lf 16714363 17386257)) (.spT (.lf 15677216 15677216) (.lf 16698088 17369982)))) (.spT (.spC (.spT (.lf 10195819 10195819) (.lf 12930302 12930302)) (.spT (.lf 10180978 10180978) (.lf 12916697 12916697))) (.spC (.spT (.lf 15664785 15664785) (.lf 16690093 17361762)) (.spT (.lf 15652417 15652417) (.lf 16681971 17353641))))) (.spC (.spT (.lf 22515019 22515019) (.lf 24732314 25751970)) (.spT (.lf 22496346 22496346) (.lf 24708221 25739923))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10166201 10166201) (.lf 12903156 12903156)) (.spT (.lf 10151487 10151487) (.lf 12889677 12889677))) (.spC (.spT (.lf 15640111 15640111) (.lf 16671658 17333555)) (.spT (.lf 15627866 15627866) (.lf 16655393 17325423)))) (.spT (.spC (.spT (.lf 10136837 10136837) (.lf 12876260 12876260)) (.spT (.lf 10122249 10122249) (.lf 12862905 12862905))) (.spC (.spT (.lf 15615682 15615682) (.lf 16639286 17309104)) (.spT (.lf 15603560 15603560) (.lf 16639286 17300987))))) (.spC (.spT (.lf 22477911 22477911) (.lf 24702423 25730011)) (.spT (.lf 22459711 22459711) (.lf 24678229 25705816)))) (.spT (.spC (.spT (.spC (.spT (.lf 10107724 10107724) (.lf 12849611 12849611)) (.spT (.lf 10093261 10093261) (.lf 12836378 12836378))) (.spC (.spT (.lf 15591497 15591497) (.lf 16622974 17293124)) (.spT (.lf 15579495 15579495) (.lf 16614865 17276906)))) (.spT (.spC (.spT (.lf 10078860 10078860) (.lf 12823206 12823206)) (.spT (.lf 10064520 10064520) (.lf 12810094 12810094))) (.spC (.spT (.lf 15567552 15567552) (.lf 16606851 17267345)) (.spT (.lf 15555669 15555669) (.lf 16590665 17251158))))) (.spC (.spT (.lf 22441743 22441743) (.lf 24671892 25683748)) (.spT (.lf 22424005 22424005) (.lf 24647892 25671748)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10050241 10050241) (.lf 12797042 12797042)) (.spT (.lf 10036022 10036022) (.lf 12784050 12784050))) (.spC (.spT (.lf 15543844 15543844) (.lf 16582500 17239305)) (.spT (.lf 15532078 15532078) (.lf 16566338 17231224)))) (.spT (.spC (.spT (.lf 10021863 10021863) (.lf 12771117 12771117)) (.spT (.lf 10007765 10007765) (.lf 12758242 12758242))) (.spC (.spT (.lf 15520370 15520370) (.lf 16564042 17220636)) (.spT (.lf 15508720 15508720) (.lf 16547859 17204452))))) (.spC (.spT (.lf 22406492 22406492) (.lf 24642302 25650608)) (.spT (.lf 22389202 22389202) (.lf 24618214 25626520)))) (.spT (.spC (.spT (.spC (.spT (.lf 9993725 9993725) (.lf 12745426 12745426)) (.spT (.lf 9979745 9979745) (.lf 12732668 12732668))) (.spC (.spT (.lf 15497127 15497127) (.lf 16539798 17193985)) (.spT (.lf 15485591 15485591) (.lf 16531722 17185909)))) (.spT (.spC (.spT (.lf 9965823 9965823) (.lf 12719968 12719968)) (.spT (.lf 9951959 9951959) (.lf 12707324 12707324))) (.spC (.spT (.lf 15474112 15474112) (.lf 16515617 17170910)) (.spT (.lf 15462689 15462689) (.lf 16507557 17162850))))) (.spC (.spT (.lf 22372133 22372133) (.lf 24618261 25616730)) (.spT (.lf 22355281 22355281) (.lf 24594219 25616730))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9938154 9938154) (.lf 12694738 12694738)) (.spT (.lf 9924406 9924406) (.lf 12682208 12682208))) (.spC (.spT (.lf 15451322 15451322) (.lf 16499481 17147054)) (.spT (.lf 15440011 15440011) (.lf 16483376 17139002)))) (.spT (.spC (.spT (.lf 9910715 9910715) (.lf 12669735 12669735)) (.spT (.lf 9897081 9897081) (.lf 12657317 12657317))) (.spC (.spT (.lf 15428755 15428755) (.lf 16475324 17130723)) (.spT (.lf 15417554 15417554) (.lf 16467287 17114650))))) (.spC (.spT (.lf 22338644 22338644) (.lf 24594208 25592227)) (.spT (.lf 22322219 22322219) (.lf 24570213 25568233)))) (.spT (.spC (.spT (.spC (.spT (.lf 9883503 9883503) (.lf 12644955 12644955)) (.spT (.lf 9869982 9869982) (.lf 12632649 12632649))) (.spC (.spT (.lf 15406407 15406407) (.lf 16456656 17108176)) (.spT (.lf 15395315 15395315) (.lf 16448613 17092089)))) (.spT (.spC (.spT (.lf 9856517 9856517) (.lf 12620397 12620397)) (.spT (.lf 9843107 9843107) (.lf 12608199 12608199))) (.spC (.spT (.lf 15384277 15384277) (.lf 16435120 17089233)) (.spT (.lf 15373292 15373292) (.lf 16427103 17073199))))) (.spC (.spT (.lf 22306003 22306003) (.lf 24558198 25558505)) (.spT (.lf 22289994 22289994) (.lf 24546219 25546526)))))) = true) :=
  ⟨c4_B0d_sub_66, c4_B0d_sub_67, c4_B0d_sub_68⟩
