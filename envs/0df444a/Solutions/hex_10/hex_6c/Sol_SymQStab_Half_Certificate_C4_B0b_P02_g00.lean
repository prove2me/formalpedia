-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:20:08.493181+00:00
-- url     : https://prove2.me/submissions/c022f07c-880c-41ae-bf52-1e96a5e6b345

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

private theorem c4_B0b_sub_39_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209223512558019086841056067584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12623130 12623130) (.lf 13658503 13867899)) (.spT (.lf 12592486 12592486) (.lf 13631826 13834553))) (.lf 18303099 18303099)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_39_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209223512558019086841056067584, 0, true⟩ ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12562028 12562028) (.lf 13596419 13806037)) (.spT (.lf 12531756 12531756) (.lf 13569941 13779559))) (.lf 18246928 18246928)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_39_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22859350 22859350) (.lf 24913173 25361593)) (.spT (.lf 22806976 22806976) (.lf 24852320 25300740))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_39_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423209242855371132920907851366400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12501667 12501667) (.lf 13543385 13753714)) (.spT (.lf 12471759 12471759) (.lf 13503823 13714152))) (.lf 18191482 18191482)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_39_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209242855371132920907851366400, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12442032 12442032) (.lf 13477449 13692191)) (.spT (.lf 12412483 12412483) (.lf 13451177 13659351))) (.lf 18136746 18136746)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_39_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22755315 22755315) (.lf 24821163 25275702)) (.spT (.lf 22704355 22704355) (.lf 24772920 25203337))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_39_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209262198184246754974646665216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12383111 12383111) (.lf 13422779 13631619)) (.spT (.lf 12353913 12353913) (.lf 13396588 13598880))) (.lf 18082708 18082708)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_39_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209262198184246754974646665216, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12324890 12324890) (.lf 13364079 13573080)) (.spT (.lf 12296039 12296039) (.lf 13337990 13540469))) (.lf 18029355 18029355)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_39_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22654082 22654082) (.lf 24719354 25161162)) (.spT (.lf 22604485 22604485) (.lf 24671191 25113000))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_39_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209281540997360589041441964032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12267358 12267358) (.lf 13305455 13511719)) (.spT (.lf 12238846 12238846) (.lf 13279443 13485707))) (.lf 17976674 17976674)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_39_p10 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209281540997360589041441964032, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12210501 12210501) (.lf 13253633 13454656)) (.spT (.lf 12182323 12182323) (.lf 13227721 13428745))) (.lf 17924654 17924654)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_39_p11 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22555549 22555549) (.lf 24629516 25072860)) (.spT (.lf 22507265 22507265) (.lf 24581435 25024779))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_39 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12623130 12623130) (.lf 13658503 13867899)) (.spT (.lf 12592486 12592486) (.lf 13631826 13834553))) (.lf 18303099 18303099)) (.spT (.spC (.spT (.lf 12562028 12562028) (.lf 13596419 13806037)) (.spT (.lf 12531756 12531756) (.lf 13569941 13779559))) (.lf 18246928 18246928))) (.spC (.spT (.lf 22859350 22859350) (.lf 24913173 25361593)) (.spT (.lf 22806976 22806976) (.lf 24852320 25300740)))) (.spT (.spC (.spT (.spC (.spT (.lf 12501667 12501667) (.lf 13543385 13753714)) (.spT (.lf 12471759 12471759) (.lf 13503823 13714152))) (.lf 18191482 18191482)) (.spT (.spC (.spT (.lf 12442032 12442032) (.lf 13477449 13692191)) (.spT (.lf 12412483 12412483) (.lf 13451177 13659351))) (.lf 18136746 18136746))) (.spC (.spT (.lf 22755315 22755315) (.lf 24821163 25275702)) (.spT (.lf 22704355 22704355) (.lf 24772920 25203337))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12383111 12383111) (.lf 13422779 13631619)) (.spT (.lf 12353913 12353913) (.lf 13396588 13598880))) (.lf 18082708 18082708)) (.spT (.spC (.spT (.lf 12324890 12324890) (.lf 13364079 13573080)) (.spT (.lf 12296039 12296039) (.lf 13337990 13540469))) (.lf 18029355 18029355))) (.spC (.spT (.lf 22654082 22654082) (.lf 24719354 25161162)) (.spT (.lf 22604485 22604485) (.lf 24671191 25113000)))) (.spT (.spC (.spT (.spC (.spT (.lf 12267358 12267358) (.lf 13305455 13511719)) (.spT (.lf 12238846 12238846) (.lf 13279443 13485707))) (.lf 17976674 17976674)) (.spT (.spC (.spT (.lf 12210501 12210501) (.lf 13253633 13454656)) (.spT (.lf 12182323 12182323) (.lf 13227721 13428745))) (.lf 17924654 17924654))) (.spC (.spT (.lf 22555549 22555549) (.lf 24629516 25072860)) (.spT (.lf 22507265 22507265) (.lf 24581435 25024779)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209223512558019086841056067584, 0, true⟩) (by decide +kernel) c4_B0b_sub_39_p0 c4_B0b_sub_39_p1) c4_B0b_sub_39_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209242855371132920907851366400, 0, true⟩) (by decide +kernel) c4_B0b_sub_39_p3 c4_B0b_sub_39_p4) c4_B0b_sub_39_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209262198184246754974646665216, 0, true⟩) (by decide +kernel) c4_B0b_sub_39_p6 c4_B0b_sub_39_p7) c4_B0b_sub_39_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209281540997360589041441964032, 0, true⟩) (by decide +kernel) c4_B0b_sub_39_p9 c4_B0b_sub_39_p10) c4_B0b_sub_39_p11)))

private theorem c4_B0b_sub_40_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209300883810474423108237262848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12154309 12154309) (.lf 13197502 13398042)) (.spT (.lf 12126458 12126458) (.lf 13171725 13372266))) (.lf 17873283 17873283)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_40_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209300883810474423108237262848, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12098769 12098769) (.lf 13141534 13346656)) (.spT (.lf 12071240 12071240) (.lf 13122321 13321039))) (.lf 17822549 17822549)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_40_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22459619 22459619) (.lf 24521369 24964269)) (.spT (.lf 22412601 22412601) (.lf 24497446 24928384))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_40_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209320226623588257175032561664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12043870 12043870) (.lf 13090337 13288163)) (.spT (.lf 12016657 12016657) (.lf 13064795 13269007))) (.lf 17772441 17772441)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_40_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209320226623588257175032561664, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11989600 11989600) (.lf 13034718 13239018)) (.spT (.lf 11962699 11962699) (.lf 13015661 13213609))) (.lf 17722948 17722948)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_40_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22366199 22366199) (.lf 24449482 24877781)) (.spT (.lf 22320403 22320403) (.lf 24401869 24830168))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_40_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209339569436702091241827860480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11935950 11935950) (.lf 12988106 13184855)) (.spT (.lf 11909354 11909354) (.lf 12962788 13159537))) (.lf 17674060 17674060)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_40_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209339569436702091241827860480, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11882908 11882908) (.lf 12937470 13134343)) (.spT (.lf 11856612 11856612) (.lf 12912238 13102803))) (.lf 17625765 17625765)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_40_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22275201 22275201) (.lf 24354393 24786727)) (.spT (.lf 22230584 22230584) (.lf 24318822 24751156))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_40_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209358912249815925308623159296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11830464 11830464) (.lf 12888848 13084526)) (.spT (.lf 11804463 11804463) (.lf 12863748 13059426))) (.lf 17578054 17578054)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_40_p10 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209358912249815925308623159296, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11778608 11778608) (.lf 12838501 13034326)) (.spT (.lf 11752898 11752898) (.lf 12813499 13009324))) (.lf 17530917 17530917)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_40_p11 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22186541 22186541) (.lf 24289333 24715058)) (.spT (.lf 22143062 22143062) (.lf 24241986 24667710))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_40 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12154309 12154309) (.lf 13197502 13398042)) (.spT (.lf 12126458 12126458) (.lf 13171725 13372266))) (.lf 17873283 17873283)) (.spT (.spC (.spT (.lf 12098769 12098769) (.lf 13141534 13346656)) (.spT (.lf 12071240 12071240) (.lf 13122321 13321039))) (.lf 17822549 17822549))) (.spC (.spT (.lf 22459619 22459619) (.lf 24521369 24964269)) (.spT (.lf 22412601 22412601) (.lf 24497446 24928384)))) (.spT (.spC (.spT (.spC (.spT (.lf 12043870 12043870) (.lf 13090337 13288163)) (.spT (.lf 12016657 12016657) (.lf 13064795 13269007))) (.lf 17772441 17772441)) (.spT (.spC (.spT (.lf 11989600 11989600) (.lf 13034718 13239018)) (.spT (.lf 11962699 11962699) (.lf 13015661 13213609))) (.lf 17722948 17722948))) (.spC (.spT (.lf 22366199 22366199) (.lf 24449482 24877781)) (.spT (.lf 22320403 22320403) (.lf 24401869 24830168))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11935950 11935950) (.lf 12988106 13184855)) (.spT (.lf 11909354 11909354) (.lf 12962788 13159537))) (.lf 17674060 17674060)) (.spT (.spC (.spT (.lf 11882908 11882908) (.lf 12937470 13134343)) (.spT (.lf 11856612 11856612) (.lf 12912238 13102803))) (.lf 17625765 17625765))) (.spC (.spT (.lf 22275201 22275201) (.lf 24354393 24786727)) (.spT (.lf 22230584 22230584) (.lf 24318822 24751156)))) (.spT (.spC (.spT (.spC (.spT (.lf 11830464 11830464) (.lf 12888848 13084526)) (.spT (.lf 11804463 11804463) (.lf 12863748 13059426))) (.lf 17578054 17578054)) (.spT (.spC (.spT (.lf 11778608 11778608) (.lf 12838501 13034326)) (.spT (.lf 11752898 11752898) (.lf 12813499 13009324))) (.lf 17530917 17530917))) (.spC (.spT (.lf 22186541 22186541) (.lf 24289333 24715058)) (.spT (.lf 22143062 22143062) (.lf 24241986 24667710)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209300883810474423108237262848, 0, true⟩) (by decide +kernel) c4_B0b_sub_40_p0 c4_B0b_sub_40_p1) c4_B0b_sub_40_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209320226623588257175032561664, 0, true⟩) (by decide +kernel) c4_B0b_sub_40_p3 c4_B0b_sub_40_p4) c4_B0b_sub_40_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209339569436702091241827860480, 0, true⟩) (by decide +kernel) c4_B0b_sub_40_p6 c4_B0b_sub_40_p7) c4_B0b_sub_40_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209358912249815925308623159296, 0, true⟩) (by decide +kernel) c4_B0b_sub_40_p9 c4_B0b_sub_40_p10) c4_B0b_sub_40_p11)))

private theorem c4_B0b_sub_41_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209378255062929759375418458112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11727330 11727330) (.lf 12785320 12977648)) (.spT (.lf 11701905 11701905) (.lf 12760398 12952726))) (.lf 17484344 17484344)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_41_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209378255062929759375418458112, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11676620 11676620) (.lf 12735548 12927998)) (.spT (.lf 11651476 11651476) (.lf 12710698 12903148))) (.lf 17438325 17438325)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_41_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22100139 22100139) (.lf 24199420 24625063)) (.spT (.lf 22057760 22057760) (.lf 24152156 24577798))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_41_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209397597876043593442213756928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11626469 11626469) (.lf 12683656 12878291)) (.spT (.lf 11601600 11601600) (.lf 12665094 12853543))) (.lf 17392851 17392851)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_41_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209397597876043593442213756928, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11576868 11576868) (.lf 12638108 12827795)) (.spT (.lf 11552270 11552270) (.lf 12613461 12803147))) (.lf 17347913 17347913)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_41_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22015917 22015917) (.lf 24116846 24544314)) (.spT (.lf 21974601 21974601) (.lf 24081536 24497233))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_41_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209416940689157427509009055744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11527807 11527807) (.lf 12591986 12780081)) (.spT (.lf 11503476 11503476) (.lf 12573550 12755499))) (.lf 17303502 17303502)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_41_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209416940689157427509009055744, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11479277 11479277) (.lf 12549159 12730154)) (.spT (.lf 11455209 11455209) (.lf 12524673 12705668))) (.lf 17259609 17259609)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_41_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21933804 21933804) (.lf 24037427 24464546)) (.spT (.lf 21893515 21893515) (.lf 24002216 24417597))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_41_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209436283502271261575804354560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11431271 11431271) (.lf 12495706 12679420)) (.spT (.lf 11407461 11407461) (.lf 12477429 12661143))) (.lf 17216227 17216227)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_41_p10 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209436283502271261575804354560, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11383779 11383779) (.lf 12447049 12637442)) (.spT (.lf 11360223 11360223) (.lf 12428834 12613155))) (.lf 17173345 17173345)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_41_p11 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21853728 21853728) (.lf 23969859 24387075)) (.spT (.lf 21814433 21814433) (.lf 23923043 24340259))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_41 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11727330 11727330) (.lf 12785320 12977648)) (.spT (.lf 11701905 11701905) (.lf 12760398 12952726))) (.lf 17484344 17484344)) (.spT (.spC (.spT (.lf 11676620 11676620) (.lf 12735548 12927998)) (.spT (.lf 11651476 11651476) (.lf 12710698 12903148))) (.lf 17438325 17438325))) (.spC (.spT (.lf 22100139 22100139) (.lf 24199420 24625063)) (.spT (.lf 22057760 22057760) (.lf 24152156 24577798)))) (.spT (.spC (.spT (.spC (.spT (.lf 11626469 11626469) (.lf 12683656 12878291)) (.spT (.lf 11601600 11601600) (.lf 12665094 12853543))) (.lf 17392851 17392851)) (.spT (.spC (.spT (.lf 11576868 11576868) (.lf 12638108 12827795)) (.spT (.lf 11552270 11552270) (.lf 12613461 12803147))) (.lf 17347913 17347913))) (.spC (.spT (.lf 22015917 22015917) (.lf 24116846 24544314)) (.spT (.lf 21974601 21974601) (.lf 24081536 24497233))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11527807 11527807) (.lf 12591986 12780081)) (.spT (.lf 11503476 11503476) (.lf 12573550 12755499))) (.lf 17303502 17303502)) (.spT (.spC (.spT (.lf 11479277 11479277) (.lf 12549159 12730154)) (.spT (.lf 11455209 11455209) (.lf 12524673 12705668))) (.lf 17259609 17259609))) (.spC (.spT (.lf 21933804 21933804) (.lf 24037427 24464546)) (.spT (.lf 21893515 21893515) (.lf 24002216 24417597)))) (.spT (.spC (.spT (.spC (.spT (.lf 11431271 11431271) (.lf 12495706 12679420)) (.spT (.lf 11407461 11407461) (.lf 12477429 12661143))) (.lf 17216227 17216227)) (.spT (.spC (.spT (.lf 11383779 11383779) (.lf 12447049 12637442)) (.spT (.lf 11360223 11360223) (.lf 12428834 12613155))) (.lf 17173345 17173345))) (.spC (.spT (.lf 21853728 21853728) (.lf 23969859 24387075)) (.spT (.lf 21814433 21814433) (.lf 23923043 24340259)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209378255062929759375418458112, 0, true⟩) (by decide +kernel) c4_B0b_sub_41_p0 c4_B0b_sub_41_p1) c4_B0b_sub_41_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209397597876043593442213756928, 0, true⟩) (by decide +kernel) c4_B0b_sub_41_p3 c4_B0b_sub_41_p4) c4_B0b_sub_41_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209416940689157427509009055744, 0, true⟩) (by decide +kernel) c4_B0b_sub_41_p6 c4_B0b_sub_41_p7) c4_B0b_sub_41_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209436283502271261575804354560, 0, true⟩) (by decide +kernel) c4_B0b_sub_41_p9 c4_B0b_sub_41_p10) c4_B0b_sub_41_p11)))

private theorem c4_B0b_sub_42_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11336793 11336793) (.lf 12404975 12586202)) (.spT (.lf 11313487 11313487) (.lf 12386812 12568039))) (.lf 17130957 17130957)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_42_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11290305 11290305) (.lf 12362631 12543990)) (.spT (.lf 11267246 11267246) (.lf 12338485 12519845))) (.lf 17089054 17089054)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_42_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21775623 21775623) (.lf 23888823 24303557)) (.spT (.lf 21737290 21737290) (.lf 23853863 24268598))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_42_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11244308 11244308) (.lf 12317191 12499117)) (.spT (.lf 11221490 11221490) (.lf 12299139 12475048))) (.lf 17047629 17047629)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_42_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11198793 11198793) (.lf 12269229 12450163)) (.spT (.lf 11176214 11176214) (.lf 12251221 12432156))) (.lf 17006674 17006674)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_42_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21699425 21699425) (.lf 23824177 24238601)) (.spT (.lf 21662022 21662022) (.lf 23777600 24192024))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_42_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11153752 11153752) (.lf 12224245 12406390)) (.spT (.lf 11131408 11131408) (.lf 12200416 12382561))) (.lf 16966181 16966181)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_42_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11109180 11109180) (.lf 12188502 12361689)) (.spT (.lf 11087066 11087066) (.lf 12164742 12343870))) (.lf 16926143 16926143)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_42_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21625073 21625073) (.lf 23754288 24159015)) (.spT (.lf 21588570 21588570) (.lf 23719475 24124202))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_42_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11065067 11065067) (.lf 12146969 12323495)) (.spT (.lf 11043181 11043181) (.lf 12123268 12299794))) (.lf 16886553 16886553)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_42_p10 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11021407 11021407) (.lf 12093681 12272606)) (.spT (.lf 10999744 10999744) (.lf 12081871 12254891))) (.lf 16847403 16847403)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_42_p11 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21552507 21552507) (.lf 23684865 24091706)) (.spT (.lf 21516877 21516877) (.lf 23650204 24057045))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_42 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11336793 11336793) (.lf 12404975 12586202)) (.spT (.lf 11313487 11313487) (.lf 12386812 12568039))) (.lf 17130957 17130957)) (.spT (.spC (.spT (.lf 11290305 11290305) (.lf 12362631 12543990)) (.spT (.lf 11267246 11267246) (.lf 12338485 12519845))) (.lf 17089054 17089054))) (.spC (.spT (.lf 21775623 21775623) (.lf 23888823 24303557)) (.spT (.lf 21737290 21737290) (.lf 23853863 24268598)))) (.spT (.spC (.spT (.spC (.spT (.lf 11244308 11244308) (.lf 12317191 12499117)) (.spT (.lf 11221490 11221490) (.lf 12299139 12475048))) (.lf 17047629 17047629)) (.spT (.spC (.spT (.lf 11198793 11198793) (.lf 12269229 12450163)) (.spT (.lf 11176214 11176214) (.lf 12251221 12432156))) (.lf 17006674 17006674))) (.spC (.spT (.lf 21699425 21699425) (.lf 23824177 24238601)) (.spT (.lf 21662022 21662022) (.lf 23777600 24192024))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11153752 11153752) (.lf 12224245 12406390)) (.spT (.lf 11131408 11131408) (.lf 12200416 12382561))) (.lf 16966181 16966181)) (.spT (.spC (.spT (.lf 11109180 11109180) (.lf 12188502 12361689)) (.spT (.lf 11087066 11087066) (.lf 12164742 12343870))) (.lf 16926143 16926143))) (.spC (.spT (.lf 21625073 21625073) (.lf 23754288 24159015)) (.spT (.lf 21588570 21588570) (.lf 23719475 24124202)))) (.spT (.spC (.spT (.spC (.spT (.lf 11065067 11065067) (.lf 12146969 12323495)) (.spT (.lf 11043181 11043181) (.lf 12123268 12299794))) (.lf 16886553 16886553)) (.spT (.spC (.spT (.lf 11021407 11021407) (.lf 12093681 12272606)) (.spT (.lf 10999744 10999744) (.lf 12081871 12254891))) (.lf 16847403 16847403))) (.spC (.spT (.lf 21552507 21552507) (.lf 23684865 24091706)) (.spT (.lf 21516877 21516877) (.lf 23650204 24057045)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩) (by decide +kernel) c4_B0b_sub_42_p0 c4_B0b_sub_42_p1) c4_B0b_sub_42_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩) (by decide +kernel) c4_B0b_sub_42_p3 c4_B0b_sub_42_p4) c4_B0b_sub_42_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩) (by decide +kernel) c4_B0b_sub_42_p6 c4_B0b_sub_42_p7) c4_B0b_sub_42_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩) (by decide +kernel) c4_B0b_sub_42_p9 c4_B0b_sub_42_p10) c4_B0b_sub_42_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12623130 12623130) (.lf 13658503 13867899)) (.spT (.lf 12592486 12592486) (.lf 13631826 13834553))) (.lf 18303099 18303099)) (.spT (.spC (.spT (.lf 12562028 12562028) (.lf 13596419 13806037)) (.spT (.lf 12531756 12531756) (.lf 13569941 13779559))) (.lf 18246928 18246928))) (.spC (.spT (.lf 22859350 22859350) (.lf 24913173 25361593)) (.spT (.lf 22806976 22806976) (.lf 24852320 25300740)))) (.spT (.spC (.spT (.spC (.spT (.lf 12501667 12501667) (.lf 13543385 13753714)) (.spT (.lf 12471759 12471759) (.lf 13503823 13714152))) (.lf 18191482 18191482)) (.spT (.spC (.spT (.lf 12442032 12442032) (.lf 13477449 13692191)) (.spT (.lf 12412483 12412483) (.lf 13451177 13659351))) (.lf 18136746 18136746))) (.spC (.spT (.lf 22755315 22755315) (.lf 24821163 25275702)) (.spT (.lf 22704355 22704355) (.lf 24772920 25203337))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12383111 12383111) (.lf 13422779 13631619)) (.spT (.lf 12353913 12353913) (.lf 13396588 13598880))) (.lf 18082708 18082708)) (.spT (.spC (.spT (.lf 12324890 12324890) (.lf 13364079 13573080)) (.spT (.lf 12296039 12296039) (.lf 13337990 13540469))) (.lf 18029355 18029355))) (.spC (.spT (.lf 22654082 22654082) (.lf 24719354 25161162)) (.spT (.lf 22604485 22604485) (.lf 24671191 25113000)))) (.spT (.spC (.spT (.spC (.spT (.lf 12267358 12267358) (.lf 13305455 13511719)) (.spT (.lf 12238846 12238846) (.lf 13279443 13485707))) (.lf 17976674 17976674)) (.spT (.spC (.spT (.lf 12210501 12210501) (.lf 13253633 13454656)) (.spT (.lf 12182323 12182323) (.lf 13227721 13428745))) (.lf 17924654 17924654))) (.spC (.spT (.lf 22555549 22555549) (.lf 24629516 25072860)) (.spT (.lf 22507265 22507265) (.lf 24581435 25024779)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12154309 12154309) (.lf 13197502 13398042)) (.spT (.lf 12126458 12126458) (.lf 13171725 13372266))) (.lf 17873283 17873283)) (.spT (.spC (.spT (.lf 12098769 12098769) (.lf 13141534 13346656)) (.spT (.lf 12071240 12071240) (.lf 13122321 13321039))) (.lf 17822549 17822549))) (.spC (.spT (.lf 22459619 22459619) (.lf 24521369 24964269)) (.spT (.lf 22412601 22412601) (.lf 24497446 24928384)))) (.spT (.spC (.spT (.spC (.spT (.lf 12043870 12043870) (.lf 13090337 13288163)) (.spT (.lf 12016657 12016657) (.lf 13064795 13269007))) (.lf 17772441 17772441)) (.spT (.spC (.spT (.lf 11989600 11989600) (.lf 13034718 13239018)) (.spT (.lf 11962699 11962699) (.lf 13015661 13213609))) (.lf 17722948 17722948))) (.spC (.spT (.lf 22366199 22366199) (.lf 24449482 24877781)) (.spT (.lf 22320403 22320403) (.lf 24401869 24830168))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11935950 11935950) (.lf 12988106 13184855)) (.spT (.lf 11909354 11909354) (.lf 12962788 13159537))) (.lf 17674060 17674060)) (.spT (.spC (.spT (.lf 11882908 11882908) (.lf 12937470 13134343)) (.spT (.lf 11856612 11856612) (.lf 12912238 13102803))) (.lf 17625765 17625765))) (.spC (.spT (.lf 22275201 22275201) (.lf 24354393 24786727)) (.spT (.lf 22230584 22230584) (.lf 24318822 24751156)))) (.spT (.spC (.spT (.spC (.spT (.lf 11830464 11830464) (.lf 12888848 13084526)) (.spT (.lf 11804463 11804463) (.lf 12863748 13059426))) (.lf 17578054 17578054)) (.spT (.spC (.spT (.lf 11778608 11778608) (.lf 12838501 13034326)) (.spT (.lf 11752898 11752898) (.lf 12813499 13009324))) (.lf 17530917 17530917))) (.spC (.spT (.lf 22186541 22186541) (.lf 24289333 24715058)) (.spT (.lf 22143062 22143062) (.lf 24241986 24667710)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11727330 11727330) (.lf 12785320 12977648)) (.spT (.lf 11701905 11701905) (.lf 12760398 12952726))) (.lf 17484344 17484344)) (.spT (.spC (.spT (.lf 11676620 11676620) (.lf 12735548 12927998)) (.spT (.lf 11651476 11651476) (.lf 12710698 12903148))) (.lf 17438325 17438325))) (.spC (.spT (.lf 22100139 22100139) (.lf 24199420 24625063)) (.spT (.lf 22057760 22057760) (.lf 24152156 24577798)))) (.spT (.spC (.spT (.spC (.spT (.lf 11626469 11626469) (.lf 12683656 12878291)) (.spT (.lf 11601600 11601600) (.lf 12665094 12853543))) (.lf 17392851 17392851)) (.spT (.spC (.spT (.lf 11576868 11576868) (.lf 12638108 12827795)) (.spT (.lf 11552270 11552270) (.lf 12613461 12803147))) (.lf 17347913 17347913))) (.spC (.spT (.lf 22015917 22015917) (.lf 24116846 24544314)) (.spT (.lf 21974601 21974601) (.lf 24081536 24497233))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11527807 11527807) (.lf 12591986 12780081)) (.spT (.lf 11503476 11503476) (.lf 12573550 12755499))) (.lf 17303502 17303502)) (.spT (.spC (.spT (.lf 11479277 11479277) (.lf 12549159 12730154)) (.spT (.lf 11455209 11455209) (.lf 12524673 12705668))) (.lf 17259609 17259609))) (.spC (.spT (.lf 21933804 21933804) (.lf 24037427 24464546)) (.spT (.lf 21893515 21893515) (.lf 24002216 24417597)))) (.spT (.spC (.spT (.spC (.spT (.lf 11431271 11431271) (.lf 12495706 12679420)) (.spT (.lf 11407461 11407461) (.lf 12477429 12661143))) (.lf 17216227 17216227)) (.spT (.spC (.spT (.lf 11383779 11383779) (.lf 12447049 12637442)) (.spT (.lf 11360223 11360223) (.lf 12428834 12613155))) (.lf 17173345 17173345))) (.spC (.spT (.lf 21853728 21853728) (.lf 23969859 24387075)) (.spT (.lf 21814433 21814433) (.lf 23923043 24340259)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11336793 11336793) (.lf 12404975 12586202)) (.spT (.lf 11313487 11313487) (.lf 12386812 12568039))) (.lf 17130957 17130957)) (.spT (.spC (.spT (.lf 11290305 11290305) (.lf 12362631 12543990)) (.spT (.lf 11267246 11267246) (.lf 12338485 12519845))) (.lf 17089054 17089054))) (.spC (.spT (.lf 21775623 21775623) (.lf 23888823 24303557)) (.spT (.lf 21737290 21737290) (.lf 23853863 24268598)))) (.spT (.spC (.spT (.spC (.spT (.lf 11244308 11244308) (.lf 12317191 12499117)) (.spT (.lf 11221490 11221490) (.lf 12299139 12475048))) (.lf 17047629 17047629)) (.spT (.spC (.spT (.lf 11198793 11198793) (.lf 12269229 12450163)) (.spT (.lf 11176214 11176214) (.lf 12251221 12432156))) (.lf 17006674 17006674))) (.spC (.spT (.lf 21699425 21699425) (.lf 23824177 24238601)) (.spT (.lf 21662022 21662022) (.lf 23777600 24192024))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11153752 11153752) (.lf 12224245 12406390)) (.spT (.lf 11131408 11131408) (.lf 12200416 12382561))) (.lf 16966181 16966181)) (.spT (.spC (.spT (.lf 11109180 11109180) (.lf 12188502 12361689)) (.spT (.lf 11087066 11087066) (.lf 12164742 12343870))) (.lf 16926143 16926143))) (.spC (.spT (.lf 21625073 21625073) (.lf 23754288 24159015)) (.spT (.lf 21588570 21588570) (.lf 23719475 24124202)))) (.spT (.spC (.spT (.spC (.spT (.lf 11065067 11065067) (.lf 12146969 12323495)) (.spT (.lf 11043181 11043181) (.lf 12123268 12299794))) (.lf 16886553 16886553)) (.spT (.spC (.spT (.lf 11021407 11021407) (.lf 12093681 12272606)) (.spT (.lf 10999744 10999744) (.lf 12081871 12254891))) (.lf 16847403 16847403))) (.spC (.spT (.lf 21552507 21552507) (.lf 23684865 24091706)) (.spT (.lf 21516877 21516877) (.lf 23650204 24057045)))))) = true) :=
  ⟨c4_B0b_sub_39, c4_B0b_sub_40, c4_B0b_sub_41, c4_B0b_sub_42⟩
