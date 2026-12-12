-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:23:45.539593+00:00
-- url     : https://prove2.me/submissions/e8bf8688-269c-4bcc-9af2-483c2cfab97e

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

private theorem c4_B0d_sub_58_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210625866508772056683715231744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13497722 13497722) (.lf 14440226 15084314)) (.spT (.lf 13465256 13465256) (.lf 14412132 15049197))) (.lf 19818399 19818399)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_58_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210625866508772056683715231744, 0, true⟩ ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13432997 13432997) (.lf 14369950 15010397)) (.spT (.lf 13400942 13400942) (.lf 14341939 14982385))) (.lf 19761173 19761173)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_58_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24887947 24887947) (.lf 26787289 28041602)) (.spT (.lf 24836556 24836556) (.lf 26735021 27989334))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_58_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423210664552134999724817305829376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13369089 13369089) (.lf 14313995 14951801)) (.spT (.lf 13337438 13337438) (.lf 14293038 14923858))) (.lf 19704739 19704739)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_58_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210664552134999724817305829376, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13305985 13305985) (.lf 14258006 14887032)) (.spT (.lf 13274728 13274728) (.lf 14230199 14859225))) (.lf 19649084 19649084)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_58_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24785940 24785940) (.lf 26682868 27947650)) (.spT (.lf 24736086 24736086) (.lf 26643839 27895611))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_58_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210703237761227392950896427008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13243667 13243667) (.lf 14193143 14824022)) (.spT (.lf 13212799 13212799) (.lf 14172352 14796301))) (.lf 19594192 19594192)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_58_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210703237761227392950896427008, 0, true⟩ ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13182122 13182122) (.lf 14139867 14760920)) (.spT (.lf 13151635 13151635) (.lf 14112290 14733343))) (.lf 19540048 19540048)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_58_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24686978 24686978) (.lf 26604796 27849185)) (.spT (.lf 24638603 24638603) (.lf 26565957 27810345))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_58_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210741923387455061084487024640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13121335 13121335) (.lf 14084720 14702507)) (.spT (.lf 13091222 13091222) (.lf 14057238 14675024))) (.lf 19486639 19486639)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_58_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210741923387455061084487024640, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13061293 13061293) (.lf 14031660 14648598)) (.spT (.lf 13031546 13031546) (.lf 13997503 14614441))) (.lf 19433951 19433951)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_58_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24590946 24590946) (.lf 26520686 27757078)) (.spT (.lf 24543994 24543994) (.lf 26468988 27705381))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_58 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13497722 13497722) (.lf 14440226 15084314)) (.spT (.lf 13465256 13465256) (.lf 14412132 15049197))) (.lf 19818399 19818399)) (.spT (.spC (.spT (.lf 13432997 13432997) (.lf 14369950 15010397)) (.spT (.lf 13400942 13400942) (.lf 14341939 14982385))) (.lf 19761173 19761173))) (.spC (.spT (.lf 24887947 24887947) (.lf 26787289 28041602)) (.spT (.lf 24836556 24836556) (.lf 26735021 27989334)))) (.spT (.spC (.spT (.spC (.spT (.lf 13369089 13369089) (.lf 14313995 14951801)) (.spT (.lf 13337438 13337438) (.lf 14293038 14923858))) (.lf 19704739 19704739)) (.spT (.spC (.spT (.lf 13305985 13305985) (.lf 14258006 14887032)) (.spT (.lf 13274728 13274728) (.lf 14230199 14859225))) (.lf 19649084 19649084))) (.spC (.spT (.lf 24785940 24785940) (.lf 26682868 27947650)) (.spT (.lf 24736086 24736086) (.lf 26643839 27895611))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13243667 13243667) (.lf 14193143 14824022)) (.spT (.lf 13212799 13212799) (.lf 14172352 14796301))) (.lf 19594192 19594192)) (.spT (.spC (.spT (.lf 13182122 13182122) (.lf 14139867 14760920)) (.spT (.lf 13151635 13151635) (.lf 14112290 14733343))) (.lf 19540048 19540048))) (.spC (.spT (.lf 24686978 24686978) (.lf 26604796 27849185)) (.spT (.lf 24638603 24638603) (.lf 26565957 27810345)))) (.spT (.spC (.spT (.spC (.spT (.lf 13121335 13121335) (.lf 14084720 14702507)) (.spT (.lf 13091222 13091222) (.lf 14057238 14675024))) (.lf 19486639 19486639)) (.spT (.spC (.spT (.lf 13061293 13061293) (.lf 14031660 14648598)) (.spT (.lf 13031546 13031546) (.lf 13997503 14614441))) (.lf 19433951 19433951))) (.spC (.spT (.lf 24590946 24590946) (.lf 26520686 27757078)) (.spT (.lf 24543994 24543994) (.lf 26468988 27705381)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210625866508772056683715231744, 0, true⟩) (by decide +kernel) c4_B0d_sub_58_p0 c4_B0d_sub_58_p1) c4_B0d_sub_58_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210664552134999724817305829376, 0, true⟩) (by decide +kernel) c4_B0d_sub_58_p3 c4_B0d_sub_58_p4) c4_B0d_sub_58_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210703237761227392950896427008, 0, true⟩) (by decide +kernel) c4_B0d_sub_58_p6 c4_B0d_sub_58_p7) c4_B0d_sub_58_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210741923387455061084487024640, 0, true⟩) (by decide +kernel) c4_B0d_sub_58_p9 c4_B0d_sub_58_p10) c4_B0d_sub_58_p11)))

private theorem c4_B0d_sub_59_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210780609013682729218077622272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13001981 13001981) (.lf 13971978 14589945)) (.spT (.lf 12972595 12972595) (.lf 13944742 14555900))) (.lf 19381970 19381970)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_59_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210780609013682729218077622272, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12943386 12943386) (.lf 13910816 14521114)) (.spT (.lf 12914354 12914354) (.lf 13890449 14493958))) (.lf 19330684 19330684)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_59_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24497734 24497734) (.lf 26432598 27659350)) (.spT (.lf 24452153 24452153) (.lf 26393878 27620630))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_59_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210819294639910397351668219904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12885496 12885496) (.lf 13856580 14463324)) (.spT (.lf 12856811 12856811) (.lf 13829516 14436260))) (.lf 19280080 19280080)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_59_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210819294639910397351668219904, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12828297 12828297) (.lf 13809278 14409610)) (.spT (.lf 12799954 12799954) (.lf 13775547 14382626))) (.lf 19230146 19230146)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_59_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24407239 24407239) (.lf 26355259 27585874)) (.spT (.lf 24362979 24362979) (.lf 26316691 27534449))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_59_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210857980266138065485258817536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12771778 12771778) (.lf 13753886 14350127)) (.spT (.lf 12743769 12743769) (.lf 13726984 14323225))) (.lf 19180869 19180869)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_59_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210857980266138065485258817536, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12715926 12715926) (.lf 13702143 14298720)) (.spT (.lf 12688247 12688247) (.lf 13675381 14265268))) (.lf 19132237 19132237)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_59_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24319361 24319361) (.lf 26268414 27482615)) (.spT (.lf 24276374 24276374) (.lf 26242773 27444155))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_59_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210896665892365733618849415168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12660730 12660730) (.lf 13648786 14237605)) (.spT (.lf 12633373 12633373) (.lf 13622181 14210999))) (.lf 19084240 19084240)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_59_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210896665892365733618849415168, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12606177 12606177) (.lf 13595614 14190197)) (.spT (.lf 12579139 12579139) (.lf 13569086 14157037))) (.lf 19036865 19036865)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_59_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24234006 24234006) (.lf 26194499 27397375)) (.spT (.lf 24192247 24192247) (.lf 26168918 27359005))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_59 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13001981 13001981) (.lf 13971978 14589945)) (.spT (.lf 12972595 12972595) (.lf 13944742 14555900))) (.lf 19381970 19381970)) (.spT (.spC (.spT (.lf 12943386 12943386) (.lf 13910816 14521114)) (.spT (.lf 12914354 12914354) (.lf 13890449 14493958))) (.lf 19330684 19330684))) (.spC (.spT (.lf 24497734 24497734) (.lf 26432598 27659350)) (.spT (.lf 24452153 24452153) (.lf 26393878 27620630)))) (.spT (.spC (.spT (.spC (.spT (.lf 12885496 12885496) (.lf 13856580 14463324)) (.spT (.lf 12856811 12856811) (.lf 13829516 14436260))) (.lf 19280080 19280080)) (.spT (.spC (.spT (.lf 12828297 12828297) (.lf 13809278 14409610)) (.spT (.lf 12799954 12799954) (.lf 13775547 14382626))) (.lf 19230146 19230146))) (.spC (.spT (.lf 24407239 24407239) (.lf 26355259 27585874)) (.spT (.lf 24362979 24362979) (.lf 26316691 27534449))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12771778 12771778) (.lf 13753886 14350127)) (.spT (.lf 12743769 12743769) (.lf 13726984 14323225))) (.lf 19180869 19180869)) (.spT (.spC (.spT (.lf 12715926 12715926) (.lf 13702143 14298720)) (.spT (.lf 12688247 12688247) (.lf 13675381 14265268))) (.lf 19132237 19132237))) (.spC (.spT (.lf 24319361 24319361) (.lf 26268414 27482615)) (.spT (.lf 24276374 24276374) (.lf 26242773 27444155)))) (.spT (.spC (.spT (.spC (.spT (.lf 12660730 12660730) (.lf 13648786 14237605)) (.spT (.lf 12633373 12633373) (.lf 13622181 14210999))) (.lf 19084240 19084240)) (.spT (.spC (.spT (.lf 12606177 12606177) (.lf 13595614 14190197)) (.spT (.lf 12579139 12579139) (.lf 13569086 14157037))) (.lf 19036865 19036865))) (.spC (.spT (.lf 24234006 24234006) (.lf 26194499 27397375)) (.spT (.lf 24192247 24192247) (.lf 26168918 27359005)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210780609013682729218077622272, 0, true⟩) (by decide +kernel) c4_B0d_sub_59_p0 c4_B0d_sub_59_p1) c4_B0d_sub_59_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210819294639910397351668219904, 0, true⟩) (by decide +kernel) c4_B0d_sub_59_p3 c4_B0d_sub_59_p4) c4_B0d_sub_59_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210857980266138065485258817536, 0, true⟩) (by decide +kernel) c4_B0d_sub_59_p6 c4_B0d_sub_59_p7) c4_B0d_sub_59_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210896665892365733618849415168, 0, true⟩) (by decide +kernel) c4_B0d_sub_59_p9 c4_B0d_sub_59_p10) c4_B0d_sub_59_p11)))

private theorem c4_B0d_sub_60_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12552257 12552257) (.lf 13542657 14129440)) (.spT (.lf 12525531 12525531) (.lf 13522819 14102990))) (.lf 18990102 18990102)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_60_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12498959 12498959) (.lf 13491459 14075682)) (.spT (.lf 12472540 12472540) (.lf 13471725 14049370))) (.lf 18943941 18943941)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_60_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24151085 24151085) (.lf 26117925 27309516)) (.spT (.lf 24110509 24110509) (.lf 26092444 27284035))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_60_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12446272 12446272) (.lf 13446826 14024900)) (.spT (.lf 12420154 12420154) (.lf 13427099 13998598))) (.lf 18898370 18898370)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_60_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12394185 12394185) (.lf 13401009 13971661)) (.spT (.lf 12368364 12368364) (.lf 13374784 13945436))) (.lf 18853380 18853380)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_60_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24070511 24070511) (.lf 26059978 27240337)) (.spT (.lf 24031078 24031078) (.lf 26021785 27202145))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_60_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12342689 12342689) (.lf 13351936 13927872)) (.spT (.lf 12317159 12317159) (.lf 13325908 13895338))) (.lf 18808960 18808960)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_60_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12291773 12291773) (.lf 13299913 13868383)) (.spT (.lf 12266530 12266530) (.lf 13280440 13842419))) (.lf 18765101 18765101)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_60_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23992203 23992203) (.lf 25983642 27165489)) (.spT (.lf 23953874 23953874) (.lf 25945598 27127446))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_60_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12241428 12241428) (.lf 13257309 13824229)) (.spT (.lf 12216466 12216466) (.lf 13231542 13798461))) (.lf 18721793 18721793)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_60_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12191644 12191644) (.lf 13205623 13766452)) (.spT (.lf 12166959 12166959) (.lf 13179932 13740760))) (.lf 18679027 18679027)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_60_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23916083 23916083) (.lf 25920236 27088447)) (.spT (.lf 23878820 23878820) (.lf 25882341 27050552))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_60 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12552257 12552257) (.lf 13542657 14129440)) (.spT (.lf 12525531 12525531) (.lf 13522819 14102990))) (.lf 18990102 18990102)) (.spT (.spC (.spT (.lf 12498959 12498959) (.lf 13491459 14075682)) (.spT (.lf 12472540 12472540) (.lf 13471725 14049370))) (.lf 18943941 18943941))) (.spC (.spT (.lf 24151085 24151085) (.lf 26117925 27309516)) (.spT (.lf 24110509 24110509) (.lf 26092444 27284035)))) (.spT (.spC (.spT (.spC (.spT (.lf 12446272 12446272) (.lf 13446826 14024900)) (.spT (.lf 12420154 12420154) (.lf 13427099 13998598))) (.lf 18898370 18898370)) (.spT (.spC (.spT (.lf 12394185 12394185) (.lf 13401009 13971661)) (.spT (.lf 12368364 12368364) (.lf 13374784 13945436))) (.lf 18853380 18853380))) (.spC (.spT (.lf 24070511 24070511) (.lf 26059978 27240337)) (.spT (.lf 24031078 24031078) (.lf 26021785 27202145))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12342689 12342689) (.lf 13351936 13927872)) (.spT (.lf 12317159 12317159) (.lf 13325908 13895338))) (.lf 18808960 18808960)) (.spT (.spC (.spT (.lf 12291773 12291773) (.lf 13299913 13868383)) (.spT (.lf 12266530 12266530) (.lf 13280440 13842419))) (.lf 18765101 18765101))) (.spC (.spT (.lf 23992203 23992203) (.lf 25983642 27165489)) (.spT (.lf 23953874 23953874) (.lf 25945598 27127446)))) (.spT (.spC (.spT (.spC (.spT (.lf 12241428 12241428) (.lf 13257309 13824229)) (.spT (.lf 12216466 12216466) (.lf 13231542 13798461))) (.lf 18721793 18721793)) (.spT (.spC (.spT (.lf 12191644 12191644) (.lf 13205623 13766452)) (.spT (.lf 12166959 12166959) (.lf 13179932 13740760))) (.lf 18679027 18679027))) (.spC (.spT (.lf 23916083 23916083) (.lf 25920236 27088447)) (.spT (.lf 23878820 23878820) (.lf 25882341 27050552)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩) (by decide +kernel) c4_B0d_sub_60_p0 c4_B0d_sub_60_p1) c4_B0d_sub_60_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩) (by decide +kernel) c4_B0d_sub_60_p3 c4_B0d_sub_60_p4) c4_B0d_sub_60_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩) (by decide +kernel) c4_B0d_sub_60_p6 c4_B0d_sub_60_p7) c4_B0d_sub_60_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩) (by decide +kernel) c4_B0d_sub_60_p9 c4_B0d_sub_60_p10) c4_B0d_sub_60_p11)))

private theorem c4_B0d_sub_61_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12142411 12142411) (.lf 13157262 13718339)) (.spT (.lf 12117999 12117999) (.lf 13131639 13692716))) (.lf 18636793 18636793)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_61_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12093722 12093722) (.lf 13118828 13667451)) (.spT (.lf 12069577 12069577) (.lf 13086893 13648290))) (.lf 18595084 18595084)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_61_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23842077 23842077) (.lf 25850682 27020639)) (.spT (.lf 23805844 23805844) (.lf 25825425 26982753))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_61_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12045565 12045565) (.lf 13061358 13621351)) (.spT (.lf 12021685 12021685) (.lf 13042244 13595866))) (.lf 18553889 18553889)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_61_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11997934 11997934) (.lf 13023129 13577090)) (.spT (.lf 11974313 11974313) (.lf 13004071 13551679))) (.lf 18513201 18513201)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_61_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23770113 23770113) (.lf 25787668 26946638)) (.spT (.lf 23734876 23734876) (.lf 25762497 26921467))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_61_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11950819 11950819) (.lf 12978706 13526195)) (.spT (.lf 11927453 11927453) (.lf 12959695 13507183))) (.lf 18473011 18473011)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_61_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11904212 11904212) (.lf 12934327 13482153)) (.spT (.lf 11881097 11881097) (.lf 12915371 13456878))) (.lf 18433312 18433312)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_61_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23700125 23700125) (.lf 25724741 26882874)) (.spT (.lf 23665850 23665850) (.lf 25699655 26845246))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_61_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11858105 11858105) (.lf 12892546 13432686)) (.spT (.lf 11835237 11835237) (.lf 12867341 13407481))) (.lf 18394095 18394095)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_61_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11812490 11812490) (.lf 12848559 13387756)) (.spT (.lf 11789865 11789865) (.lf 12829701 13368898))) (.lf 18355351 18355351)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_61_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23632046 23632046) (.lf 25667197 26814457)) (.spT (.lf 23598703 23598703) (.lf 25654658 26789379))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_61 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12142411 12142411) (.lf 13157262 13718339)) (.spT (.lf 12117999 12117999) (.lf 13131639 13692716))) (.lf 18636793 18636793)) (.spT (.spC (.spT (.lf 12093722 12093722) (.lf 13118828 13667451)) (.spT (.lf 12069577 12069577) (.lf 13086893 13648290))) (.lf 18595084 18595084))) (.spC (.spT (.lf 23842077 23842077) (.lf 25850682 27020639)) (.spT (.lf 23805844 23805844) (.lf 25825425 26982753)))) (.spT (.spC (.spT (.spC (.spT (.lf 12045565 12045565) (.lf 13061358 13621351)) (.spT (.lf 12021685 12021685) (.lf 13042244 13595866))) (.lf 18553889 18553889)) (.spT (.spC (.spT (.lf 11997934 11997934) (.lf 13023129 13577090)) (.spT (.lf 11974313 11974313) (.lf 13004071 13551679))) (.lf 18513201 18513201))) (.spC (.spT (.lf 23770113 23770113) (.lf 25787668 26946638)) (.spT (.lf 23734876 23734876) (.lf 25762497 26921467))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11950819 11950819) (.lf 12978706 13526195)) (.spT (.lf 11927453 11927453) (.lf 12959695 13507183))) (.lf 18473011 18473011)) (.spT (.spC (.spT (.lf 11904212 11904212) (.lf 12934327 13482153)) (.spT (.lf 11881097 11881097) (.lf 12915371 13456878))) (.lf 18433312 18433312))) (.spC (.spT (.lf 23700125 23700125) (.lf 25724741 26882874)) (.spT (.lf 23665850 23665850) (.lf 25699655 26845246)))) (.spT (.spC (.spT (.spC (.spT (.lf 11858105 11858105) (.lf 12892546 13432686)) (.spT (.lf 11835237 11835237) (.lf 12867341 13407481))) (.lf 18394095 18394095)) (.spT (.spC (.spT (.lf 11812490 11812490) (.lf 12848559 13387756)) (.spT (.lf 11789865 11789865) (.lf 12829701 13368898))) (.lf 18355351 18355351))) (.spC (.spT (.lf 23632046 23632046) (.lf 25667197 26814457)) (.spT (.lf 23598703 23598703) (.lf 25654658 26789379)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩) (by decide +kernel) c4_B0d_sub_61_p0 c4_B0d_sub_61_p1) c4_B0d_sub_61_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩) (by decide +kernel) c4_B0d_sub_61_p3 c4_B0d_sub_61_p4) c4_B0d_sub_61_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩) (by decide +kernel) c4_B0d_sub_61_p6 c4_B0d_sub_61_p7) c4_B0d_sub_61_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩) (by decide +kernel) c4_B0d_sub_61_p9 c4_B0d_sub_61_p10) c4_B0d_sub_61_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13497722 13497722) (.lf 14440226 15084314)) (.spT (.lf 13465256 13465256) (.lf 14412132 15049197))) (.lf 19818399 19818399)) (.spT (.spC (.spT (.lf 13432997 13432997) (.lf 14369950 15010397)) (.spT (.lf 13400942 13400942) (.lf 14341939 14982385))) (.lf 19761173 19761173))) (.spC (.spT (.lf 24887947 24887947) (.lf 26787289 28041602)) (.spT (.lf 24836556 24836556) (.lf 26735021 27989334)))) (.spT (.spC (.spT (.spC (.spT (.lf 13369089 13369089) (.lf 14313995 14951801)) (.spT (.lf 13337438 13337438) (.lf 14293038 14923858))) (.lf 19704739 19704739)) (.spT (.spC (.spT (.lf 13305985 13305985) (.lf 14258006 14887032)) (.spT (.lf 13274728 13274728) (.lf 14230199 14859225))) (.lf 19649084 19649084))) (.spC (.spT (.lf 24785940 24785940) (.lf 26682868 27947650)) (.spT (.lf 24736086 24736086) (.lf 26643839 27895611))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13243667 13243667) (.lf 14193143 14824022)) (.spT (.lf 13212799 13212799) (.lf 14172352 14796301))) (.lf 19594192 19594192)) (.spT (.spC (.spT (.lf 13182122 13182122) (.lf 14139867 14760920)) (.spT (.lf 13151635 13151635) (.lf 14112290 14733343))) (.lf 19540048 19540048))) (.spC (.spT (.lf 24686978 24686978) (.lf 26604796 27849185)) (.spT (.lf 24638603 24638603) (.lf 26565957 27810345)))) (.spT (.spC (.spT (.spC (.spT (.lf 13121335 13121335) (.lf 14084720 14702507)) (.spT (.lf 13091222 13091222) (.lf 14057238 14675024))) (.lf 19486639 19486639)) (.spT (.spC (.spT (.lf 13061293 13061293) (.lf 14031660 14648598)) (.spT (.lf 13031546 13031546) (.lf 13997503 14614441))) (.lf 19433951 19433951))) (.spC (.spT (.lf 24590946 24590946) (.lf 26520686 27757078)) (.spT (.lf 24543994 24543994) (.lf 26468988 27705381)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13001981 13001981) (.lf 13971978 14589945)) (.spT (.lf 12972595 12972595) (.lf 13944742 14555900))) (.lf 19381970 19381970)) (.spT (.spC (.spT (.lf 12943386 12943386) (.lf 13910816 14521114)) (.spT (.lf 12914354 12914354) (.lf 13890449 14493958))) (.lf 19330684 19330684))) (.spC (.spT (.lf 24497734 24497734) (.lf 26432598 27659350)) (.spT (.lf 24452153 24452153) (.lf 26393878 27620630)))) (.spT (.spC (.spT (.spC (.spT (.lf 12885496 12885496) (.lf 13856580 14463324)) (.spT (.lf 12856811 12856811) (.lf 13829516 14436260))) (.lf 19280080 19280080)) (.spT (.spC (.spT (.lf 12828297 12828297) (.lf 13809278 14409610)) (.spT (.lf 12799954 12799954) (.lf 13775547 14382626))) (.lf 19230146 19230146))) (.spC (.spT (.lf 24407239 24407239) (.lf 26355259 27585874)) (.spT (.lf 24362979 24362979) (.lf 26316691 27534449))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12771778 12771778) (.lf 13753886 14350127)) (.spT (.lf 12743769 12743769) (.lf 13726984 14323225))) (.lf 19180869 19180869)) (.spT (.spC (.spT (.lf 12715926 12715926) (.lf 13702143 14298720)) (.spT (.lf 12688247 12688247) (.lf 13675381 14265268))) (.lf 19132237 19132237))) (.spC (.spT (.lf 24319361 24319361) (.lf 26268414 27482615)) (.spT (.lf 24276374 24276374) (.lf 26242773 27444155)))) (.spT (.spC (.spT (.spC (.spT (.lf 12660730 12660730) (.lf 13648786 14237605)) (.spT (.lf 12633373 12633373) (.lf 13622181 14210999))) (.lf 19084240 19084240)) (.spT (.spC (.spT (.lf 12606177 12606177) (.lf 13595614 14190197)) (.spT (.lf 12579139 12579139) (.lf 13569086 14157037))) (.lf 19036865 19036865))) (.spC (.spT (.lf 24234006 24234006) (.lf 26194499 27397375)) (.spT (.lf 24192247 24192247) (.lf 26168918 27359005)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12552257 12552257) (.lf 13542657 14129440)) (.spT (.lf 12525531 12525531) (.lf 13522819 14102990))) (.lf 18990102 18990102)) (.spT (.spC (.spT (.lf 12498959 12498959) (.lf 13491459 14075682)) (.spT (.lf 12472540 12472540) (.lf 13471725 14049370))) (.lf 18943941 18943941))) (.spC (.spT (.lf 24151085 24151085) (.lf 26117925 27309516)) (.spT (.lf 24110509 24110509) (.lf 26092444 27284035)))) (.spT (.spC (.spT (.spC (.spT (.lf 12446272 12446272) (.lf 13446826 14024900)) (.spT (.lf 12420154 12420154) (.lf 13427099 13998598))) (.lf 18898370 18898370)) (.spT (.spC (.spT (.lf 12394185 12394185) (.lf 13401009 13971661)) (.spT (.lf 12368364 12368364) (.lf 13374784 13945436))) (.lf 18853380 18853380))) (.spC (.spT (.lf 24070511 24070511) (.lf 26059978 27240337)) (.spT (.lf 24031078 24031078) (.lf 26021785 27202145))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12342689 12342689) (.lf 13351936 13927872)) (.spT (.lf 12317159 12317159) (.lf 13325908 13895338))) (.lf 18808960 18808960)) (.spT (.spC (.spT (.lf 12291773 12291773) (.lf 13299913 13868383)) (.spT (.lf 12266530 12266530) (.lf 13280440 13842419))) (.lf 18765101 18765101))) (.spC (.spT (.lf 23992203 23992203) (.lf 25983642 27165489)) (.spT (.lf 23953874 23953874) (.lf 25945598 27127446)))) (.spT (.spC (.spT (.spC (.spT (.lf 12241428 12241428) (.lf 13257309 13824229)) (.spT (.lf 12216466 12216466) (.lf 13231542 13798461))) (.lf 18721793 18721793)) (.spT (.spC (.spT (.lf 12191644 12191644) (.lf 13205623 13766452)) (.spT (.lf 12166959 12166959) (.lf 13179932 13740760))) (.lf 18679027 18679027))) (.spC (.spT (.lf 23916083 23916083) (.lf 25920236 27088447)) (.spT (.lf 23878820 23878820) (.lf 25882341 27050552)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12142411 12142411) (.lf 13157262 13718339)) (.spT (.lf 12117999 12117999) (.lf 13131639 13692716))) (.lf 18636793 18636793)) (.spT (.spC (.spT (.lf 12093722 12093722) (.lf 13118828 13667451)) (.spT (.lf 12069577 12069577) (.lf 13086893 13648290))) (.lf 18595084 18595084))) (.spC (.spT (.lf 23842077 23842077) (.lf 25850682 27020639)) (.spT (.lf 23805844 23805844) (.lf 25825425 26982753)))) (.spT (.spC (.spT (.spC (.spT (.lf 12045565 12045565) (.lf 13061358 13621351)) (.spT (.lf 12021685 12021685) (.lf 13042244 13595866))) (.lf 18553889 18553889)) (.spT (.spC (.spT (.lf 11997934 11997934) (.lf 13023129 13577090)) (.spT (.lf 11974313 11974313) (.lf 13004071 13551679))) (.lf 18513201 18513201))) (.spC (.spT (.lf 23770113 23770113) (.lf 25787668 26946638)) (.spT (.lf 23734876 23734876) (.lf 25762497 26921467))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11950819 11950819) (.lf 12978706 13526195)) (.spT (.lf 11927453 11927453) (.lf 12959695 13507183))) (.lf 18473011 18473011)) (.spT (.spC (.spT (.lf 11904212 11904212) (.lf 12934327 13482153)) (.spT (.lf 11881097 11881097) (.lf 12915371 13456878))) (.lf 18433312 18433312))) (.spC (.spT (.lf 23700125 23700125) (.lf 25724741 26882874)) (.spT (.lf 23665850 23665850) (.lf 25699655 26845246)))) (.spT (.spC (.spT (.spC (.spT (.lf 11858105 11858105) (.lf 12892546 13432686)) (.spT (.lf 11835237 11835237) (.lf 12867341 13407481))) (.lf 18394095 18394095)) (.spT (.spC (.spT (.lf 11812490 11812490) (.lf 12848559 13387756)) (.spT (.lf 11789865 11789865) (.lf 12829701 13368898))) (.lf 18355351 18355351))) (.spC (.spT (.lf 23632046 23632046) (.lf 25667197 26814457)) (.spT (.lf 23598703 23598703) (.lf 25654658 26789379)))))) = true) :=
  ⟨c4_B0d_sub_58, c4_B0d_sub_59, c4_B0d_sub_60, c4_B0d_sub_61⟩
