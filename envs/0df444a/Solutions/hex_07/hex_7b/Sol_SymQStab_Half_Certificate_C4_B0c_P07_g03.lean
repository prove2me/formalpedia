-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P07_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:32:20.973361+00:00
-- url     : https://prove2.me/submissions/6dd44ee7-b2dc-42d4-86e6-c5318874fea0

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_119_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13729648 13729648) (.lf 14764608 15156380)) (.spT (.lf 13715976 13715976) (.lf 14764608 15141990))) (.lf 19934360 19934360)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_119_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13702349 13702349) (.lf 14745289 15122803)) (.spT (.lf 13688768 13688768) (.lf 14730861 15108375))) (.lf 19907867 19907867)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_119_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24903603 24903603) (.lf 27003155 27749859)) (.spT (.lf 24877718 24877718) (.lf 26976862 27710419))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_119_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13675231 13675231) (.lf 14721296 15097001)) (.spT (.lf 13661739 13661739) (.lf 14706962 15082667))) (.lf 19881579 19881579)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_119_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13648292 13648292) (.lf 14692543 15072986)) (.spT (.lf 13634889 13634889) (.lf 14678223 15051506))) (.lf 19855493 19855493)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_119_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24852058 24852058) (.lf 26950466 27675332)) (.spT (.lf 24826620 24826620) (.lf 26924224 27662211))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_119_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13621530 13621530) (.lf 14669286 15051218)) (.spT (.lf 13608214 13608214) (.lf 14654988 15036920))) (.lf 19829608 19829608)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_119_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13594943 13594943) (.lf 14640680 15016761)) (.spT (.lf 13581715 13581715) (.lf 14633542 15002484))) (.lf 19803922 19803922)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_119_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24801401 24801401) (.lf 26910898 27646179)) (.spT (.lf 24776401 24776401) (.lf 26884720 27620001))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_119_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13568531 13568531) (.lf 14612124 14986191)) (.spT (.lf 13555389 13555389) (.lf 14604996 14979063))) (.lf 19778433 19778433)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_119_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13542291 13542291) (.lf 14590719 14964884)) (.spT (.lf 13529235 13529235) (.lf 14583602 14950649))) (.lf 19753140 19753140)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_119_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24751616 24751616) (.lf 26865842 27590025)) (.spT (.lf 24727045 24727045) (.lf 26839631 27563815))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_119 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13729648 13729648) (.lf 14764608 15156380)) (.spT (.lf 13715976 13715976) (.lf 14764608 15141990))) (.lf 19934360 19934360)) (.spT (.spC (.spT (.lf 13702349 13702349) (.lf 14745289 15122803)) (.spT (.lf 13688768 13688768) (.lf 14730861 15108375))) (.lf 19907867 19907867))) (.spC (.spT (.lf 24903603 24903603) (.lf 27003155 27749859)) (.spT (.lf 24877718 24877718) (.lf 26976862 27710419)))) (.spT (.spC (.spT (.spC (.spT (.lf 13675231 13675231) (.lf 14721296 15097001)) (.spT (.lf 13661739 13661739) (.lf 14706962 15082667))) (.lf 19881579 19881579)) (.spT (.spC (.spT (.lf 13648292 13648292) (.lf 14692543 15072986)) (.spT (.lf 13634889 13634889) (.lf 14678223 15051506))) (.lf 19855493 19855493))) (.spC (.spT (.lf 24852058 24852058) (.lf 26950466 27675332)) (.spT (.lf 24826620 24826620) (.lf 26924224 27662211))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13621530 13621530) (.lf 14669286 15051218)) (.spT (.lf 13608214 13608214) (.lf 14654988 15036920))) (.lf 19829608 19829608)) (.spT (.spC (.spT (.lf 13594943 13594943) (.lf 14640680 15016761)) (.spT (.lf 13581715 13581715) (.lf 14633542 15002484))) (.lf 19803922 19803922))) (.spC (.spT (.lf 24801401 24801401) (.lf 26910898 27646179)) (.spT (.lf 24776401 24776401) (.lf 26884720 27620001)))) (.spT (.spC (.spT (.spC (.spT (.lf 13568531 13568531) (.lf 14612124 14986191)) (.spT (.lf 13555389 13555389) (.lf 14604996 14979063))) (.lf 19778433 19778433)) (.spT (.spC (.spT (.lf 13542291 13542291) (.lf 14590719 14964884)) (.spT (.lf 13529235 13529235) (.lf 14583602 14950649))) (.lf 19753140 19753140))) (.spC (.spT (.lf 24751616 24751616) (.lf 26865842 27590025)) (.spT (.lf 24727045 24727045) (.lf 26839631 27563815)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219465532101794225209166790656, 0, true⟩) (by decide +kernel) c4_B0c_sub_119_p0 c4_B0c_sub_119_p1) c4_B0c_sub_119_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219542903354249561476347985920, 0, true⟩) (by decide +kernel) c4_B0c_sub_119_p3 c4_B0c_sub_119_p4) c4_B0c_sub_119_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219620274606704897743529181184, 0, true⟩) (by decide +kernel) c4_B0c_sub_119_p6 c4_B0c_sub_119_p7) c4_B0c_sub_119_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219697645859160234010710376448, 0, true⟩) (by decide +kernel) c4_B0c_sub_119_p9 c4_B0c_sub_119_p10) c4_B0c_sub_119_p11)))

private theorem c4_B0c_sub_120_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13516222 13516222) (.lf 14578359 14934700)) (.spT (.lf 13503251 13503251) (.lf 14557128 14927623))) (.lf 19728040 19728040)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_120_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13490322 13490322) (.lf 14542974 14913552)) (.spT (.lf 13477435 13477435) (.lf 14528841 14899418))) (.lf 19703132 19703132)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_120_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24702687 24702687) (.lf 26820522 27537335)) (.spT (.lf 24678538 24678538) (.lf 26781177 27497990))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_120_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13464590 13464590) (.lf 14517412 14886815)) (.spT (.lf 13451787 13451787) (.lf 14503242 14872645))) (.lf 19678414 19678414)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_120_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13439025 13439025) (.lf 14496219 14858644)) (.spT (.lf 13426304 13426304) (.lf 14482069 14844494))) (.lf 19653884 19653884)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_120_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24654598 24654598) (.lf 26781279 27484733)) (.spT (.lf 24630864 24630864) (.lf 26755100 27458554))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_120_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13413624 13413624) (.lf 14472192 14831726)) (.spT (.lf 13400985 13400985) (.lf 14451085 14817654))) (.lf 19629541 19629541)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_120_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13388386 13388386) (.lf 14444029 14803655)) (.spT (.lf 13375828 13375828) (.lf 14429978 14796630))) (.lf 19605384 19605384)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_120_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24607335 24607335) (.lf 26729023 27450103)) (.spT (.lf 24584009 24584009) (.lf 26702895 27423975))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_120_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13363311 13363311) (.lf 14422874 14775841)) (.spT (.lf 13350833 13350833) (.lf 14408844 14761811))) (.lf 19581409 19581409)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_120_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13338395 13338395) (.lf 14394800 14761852)) (.spT (.lf 13325997 13325997) (.lf 14387792 14740827))) (.lf 19557617 19557617)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_120_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24560883 24560883) (.lf 26676869 27397630)) (.spT (.lf 24537957 24537957) (.lf 26676869 27371553))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_120 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13516222 13516222) (.lf 14578359 14934700)) (.spT (.lf 13503251 13503251) (.lf 14557128 14927623))) (.lf 19728040 19728040)) (.spT (.spC (.spT (.lf 13490322 13490322) (.lf 14542974 14913552)) (.spT (.lf 13477435 13477435) (.lf 14528841 14899418))) (.lf 19703132 19703132))) (.spC (.spT (.lf 24702687 24702687) (.lf 26820522 27537335)) (.spT (.lf 24678538 24678538) (.lf 26781177 27497990)))) (.spT (.spC (.spT (.spC (.spT (.lf 13464590 13464590) (.lf 14517412 14886815)) (.spT (.lf 13451787 13451787) (.lf 14503242 14872645))) (.lf 19678414 19678414)) (.spT (.spC (.spT (.lf 13439025 13439025) (.lf 14496219 14858644)) (.spT (.lf 13426304 13426304) (.lf 14482069 14844494))) (.lf 19653884 19653884))) (.spC (.spT (.lf 24654598 24654598) (.lf 26781279 27484733)) (.spT (.lf 24630864 24630864) (.lf 26755100 27458554))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13413624 13413624) (.lf 14472192 14831726)) (.spT (.lf 13400985 13400985) (.lf 14451085 14817654))) (.lf 19629541 19629541)) (.spT (.spC (.spT (.lf 13388386 13388386) (.lf 14444029 14803655)) (.spT (.lf 13375828 13375828) (.lf 14429978 14796630))) (.lf 19605384 19605384))) (.spC (.spT (.lf 24607335 24607335) (.lf 26729023 27450103)) (.spT (.lf 24584009 24584009) (.lf 26702895 27423975)))) (.spT (.spC (.spT (.spC (.spT (.lf 13363311 13363311) (.lf 14422874 14775841)) (.spT (.lf 13350833 13350833) (.lf 14408844 14761811))) (.lf 19581409 19581409)) (.spT (.spC (.spT (.lf 13338395 13338395) (.lf 14394800 14761852)) (.spT (.lf 13325997 13325997) (.lf 14387792 14740827))) (.lf 19557617 19557617))) (.spC (.spT (.lf 24560883 24560883) (.lf 26676869 27397630)) (.spT (.lf 24537957 24537957) (.lf 26676869 27371553)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩) (by decide +kernel) c4_B0c_sub_120_p0 c4_B0c_sub_120_p1) c4_B0c_sub_120_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩) (by decide +kernel) c4_B0c_sub_120_p3 c4_B0c_sub_120_p4) c4_B0c_sub_120_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩) (by decide +kernel) c4_B0c_sub_120_p6 c4_B0c_sub_120_p7) c4_B0c_sub_120_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩) (by decide +kernel) c4_B0c_sub_120_p9 c4_B0c_sub_120_p10) c4_B0c_sub_120_p11)))

private theorem c4_B0c_sub_121_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13313639 13313639) (.lf 14369973 14728834)) (.spT (.lf 13301320 13301320) (.lf 14362980 14714849))) (.lf 19534005 19534005)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_121_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13289040 13289040) (.lf 14348967 14700904)) (.spT (.lf 13276800 13276800) (.lf 14334996 14686933))) (.lf 19510571 19510571)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_121_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24515229 24515229) (.lf 26643918 27346293)) (.spT (.lf 24492696 24492696) (.lf 26617899 27320273))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_121_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13264598 13264598) (.lf 14320969 14673310)) (.spT (.lf 13252435 13252435) (.lf 14320969 14673310))) (.lf 19487315 19487315)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_121_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13240310 13240310) (.lf 14306984 14663610)) (.spT (.lf 13228224 13228224) (.lf 14293053 14642714))) (.lf 19464234 19464234)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_121_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24470358 24470358) (.lf 26604914 27294024)) (.spT (.lf 24448211 24448211) (.lf 26578946 27268056))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_121_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13216176 13216176) (.lf 14272136 14626721)) (.spT (.lf 13204166 13204166) (.lf 14265181 14619766))) (.lf 19441327 19441327)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_121_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13192193 13192193) (.lf 14258192 14604669)) (.spT (.lf 13180259 13180259) (.lf 14244295 14597720))) (.lf 19418593 19418593)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_121_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24426256 24426256) (.lf 26553002 27244241)) (.spT (.lf 24404490 24404490) (.lf 26540043 27231282))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_121_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13168362 13168362) (.lf 14230392 14584168)) (.spT (.lf 13156502 13156502) (.lf 14223453 14570291))) (.lf 19396029 19396029)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_121_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13144680 13144680) (.lf 14209526 14556460)) (.spT (.lf 13132895 13132895) (.lf 14202598 14549532))) (.lf 19373636 19373636)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_121_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24382911 24382911) (.lf 26514125 27205085)) (.spT (.lf 24361518 24361518) (.lf 26501191 27192151))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_121 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13313639 13313639) (.lf 14369973 14728834)) (.spT (.lf 13301320 13301320) (.lf 14362980 14714849))) (.lf 19534005 19534005)) (.spT (.spC (.spT (.lf 13289040 13289040) (.lf 14348967 14700904)) (.spT (.lf 13276800 13276800) (.lf 14334996 14686933))) (.lf 19510571 19510571))) (.spC (.spT (.lf 24515229 24515229) (.lf 26643918 27346293)) (.spT (.lf 24492696 24492696) (.lf 26617899 27320273)))) (.spT (.spC (.spT (.spC (.spT (.lf 13264598 13264598) (.lf 14320969 14673310)) (.spT (.lf 13252435 13252435) (.lf 14320969 14673310))) (.lf 19487315 19487315)) (.spT (.spC (.spT (.lf 13240310 13240310) (.lf 14306984 14663610)) (.spT (.lf 13228224 13228224) (.lf 14293053 14642714))) (.lf 19464234 19464234))) (.spC (.spT (.lf 24470358 24470358) (.lf 26604914 27294024)) (.spT (.lf 24448211 24448211) (.lf 26578946 27268056))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13216176 13216176) (.lf 14272136 14626721)) (.spT (.lf 13204166 13204166) (.lf 14265181 14619766))) (.lf 19441327 19441327)) (.spT (.spC (.spT (.lf 13192193 13192193) (.lf 14258192 14604669)) (.spT (.lf 13180259 13180259) (.lf 14244295 14597720))) (.lf 19418593 19418593))) (.spC (.spT (.lf 24426256 24426256) (.lf 26553002 27244241)) (.spT (.lf 24404490 24404490) (.lf 26540043 27231282)))) (.spT (.spC (.spT (.spC (.spT (.lf 13168362 13168362) (.lf 14230392 14584168)) (.spT (.lf 13156502 13156502) (.lf 14223453 14570291))) (.lf 19396029 19396029)) (.spT (.spC (.spT (.lf 13144680 13144680) (.lf 14209526 14556460)) (.spT (.lf 13132895 13132895) (.lf 14202598 14549532))) (.lf 19373636 19373636))) (.spC (.spT (.lf 24382911 24382911) (.lf 26514125 27205085)) (.spT (.lf 24361518 24361518) (.lf 26501191 27192151)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩) (by decide +kernel) c4_B0c_sub_121_p0 c4_B0c_sub_121_p1) c4_B0c_sub_121_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩) (by decide +kernel) c4_B0c_sub_121_p3 c4_B0c_sub_121_p4) c4_B0c_sub_121_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩) (by decide +kernel) c4_B0c_sub_121_p6 c4_B0c_sub_121_p7) c4_B0c_sub_121_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩) (by decide +kernel) c4_B0c_sub_121_p9 c4_B0c_sub_121_p10) c4_B0c_sub_121_p11)))

private theorem c4_B0c_sub_122_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13121146 13121146) (.lf 14188761 14536003)) (.spT (.lf 13109434 13109434) (.lf 14174919 14522161))) (.lf 19351410 19351410)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_122_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13097759 13097759) (.lf 14161035 14508373)) (.spT (.lf 13086120 13086120) (.lf 14154124 14501462))) (.lf 19329352 19329352)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_122_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24340310 24340310) (.lf 26475298 27165958)) (.spT (.lf 24319285 24319285) (.lf 26462389 27140141))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_122_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13074518 13074518) (.lf 14140326 14485633)) (.spT (.lf 13062951 13062951) (.lf 14133424 14478732))) (.lf 19307458 19307458)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_122_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13051421 13051421) (.lf 14119561 14466197)) (.spT (.lf 13039926 13039926) (.lf 14112670 14452415))) (.lf 19285728 19285728)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_122_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24298440 24298440) (.lf 29289423 29289423)) (.spT (.lf 24277776 24277776) (.lf 29269823 29269823))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_122_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13028467 13028467) (.lf 14098942 14443433)) (.spT (.lf 13017044 13017044) (.lf 14085174 14429664))) (.lf 19264161 19264161)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_122_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13005655 13005655) (.lf 14078229 14417164)) (.spT (.lf 12994302 12994302) (.lf 14064481 14410290))) (.lf 19242755 19242755)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_122_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24257290 24257290) (.lf 26410655 27090245)) (.spT (.lf 24236980 24236980) (.lf 29231205 29231205))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_122_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12982984 12982984) (.lf 14057650 14396938)) (.spT (.lf 12971701 12971701) (.lf 14043922 14376346))) (.lf 19221509 19221509)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_122_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12960453 12960453) (.lf 14030154 14368276)) (.spT (.lf 12949239 12949239) (.lf 14023296 14361419))) (.lf 19200421 19200421)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_122_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24216846 24216846) (.lf 29212183 29212183)) (.spT (.lf 24196886 24196886) (.lf 29193350 29193350))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_122 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13121146 13121146) (.lf 14188761 14536003)) (.spT (.lf 13109434 13109434) (.lf 14174919 14522161))) (.lf 19351410 19351410)) (.spT (.spC (.spT (.lf 13097759 13097759) (.lf 14161035 14508373)) (.spT (.lf 13086120 13086120) (.lf 14154124 14501462))) (.lf 19329352 19329352))) (.spC (.spT (.lf 24340310 24340310) (.lf 26475298 27165958)) (.spT (.lf 24319285 24319285) (.lf 26462389 27140141)))) (.spT (.spC (.spT (.spC (.spT (.lf 13074518 13074518) (.lf 14140326 14485633)) (.spT (.lf 13062951 13062951) (.lf 14133424 14478732))) (.lf 19307458 19307458)) (.spT (.spC (.spT (.lf 13051421 13051421) (.lf 14119561 14466197)) (.spT (.lf 13039926 13039926) (.lf 14112670 14452415))) (.lf 19285728 19285728))) (.spC (.spT (.lf 24298440 24298440) (.lf 29289423 29289423)) (.spT (.lf 24277776 24277776) (.lf 29269823 29269823))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13028467 13028467) (.lf 14098942 14443433)) (.spT (.lf 13017044 13017044) (.lf 14085174 14429664))) (.lf 19264161 19264161)) (.spT (.spC (.spT (.lf 13005655 13005655) (.lf 14078229 14417164)) (.spT (.lf 12994302 12994302) (.lf 14064481 14410290))) (.lf 19242755 19242755))) (.spC (.spT (.lf 24257290 24257290) (.lf 26410655 27090245)) (.spT (.lf 24236980 24236980) (.lf 29231205 29231205)))) (.spT (.spC (.spT (.spC (.spT (.lf 12982984 12982984) (.lf 14057650 14396938)) (.spT (.lf 12971701 12971701) (.lf 14043922 14376346))) (.lf 19221509 19221509)) (.spT (.spC (.spT (.lf 12960453 12960453) (.lf 14030154 14368276)) (.spT (.lf 12949239 12949239) (.lf 14023296 14361419))) (.lf 19200421 19200421))) (.spC (.spT (.lf 24216846 24216846) (.lf 29212183 29212183)) (.spT (.lf 24196886 24196886) (.lf 29193350 29193350)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩) (by decide +kernel) c4_B0c_sub_122_p0 c4_B0c_sub_122_p1) c4_B0c_sub_122_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩) (by decide +kernel) c4_B0c_sub_122_p3 c4_B0c_sub_122_p4) c4_B0c_sub_122_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩) (by decide +kernel) c4_B0c_sub_122_p6 c4_B0c_sub_122_p7) c4_B0c_sub_122_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩) (by decide +kernel) c4_B0c_sub_122_p9 c4_B0c_sub_122_p10) c4_B0c_sub_122_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13729648 13729648) (.lf 14764608 15156380)) (.spT (.lf 13715976 13715976) (.lf 14764608 15141990))) (.lf 19934360 19934360)) (.spT (.spC (.spT (.lf 13702349 13702349) (.lf 14745289 15122803)) (.spT (.lf 13688768 13688768) (.lf 14730861 15108375))) (.lf 19907867 19907867))) (.spC (.spT (.lf 24903603 24903603) (.lf 27003155 27749859)) (.spT (.lf 24877718 24877718) (.lf 26976862 27710419)))) (.spT (.spC (.spT (.spC (.spT (.lf 13675231 13675231) (.lf 14721296 15097001)) (.spT (.lf 13661739 13661739) (.lf 14706962 15082667))) (.lf 19881579 19881579)) (.spT (.spC (.spT (.lf 13648292 13648292) (.lf 14692543 15072986)) (.spT (.lf 13634889 13634889) (.lf 14678223 15051506))) (.lf 19855493 19855493))) (.spC (.spT (.lf 24852058 24852058) (.lf 26950466 27675332)) (.spT (.lf 24826620 24826620) (.lf 26924224 27662211))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13621530 13621530) (.lf 14669286 15051218)) (.spT (.lf 13608214 13608214) (.lf 14654988 15036920))) (.lf 19829608 19829608)) (.spT (.spC (.spT (.lf 13594943 13594943) (.lf 14640680 15016761)) (.spT (.lf 13581715 13581715) (.lf 14633542 15002484))) (.lf 19803922 19803922))) (.spC (.spT (.lf 24801401 24801401) (.lf 26910898 27646179)) (.spT (.lf 24776401 24776401) (.lf 26884720 27620001)))) (.spT (.spC (.spT (.spC (.spT (.lf 13568531 13568531) (.lf 14612124 14986191)) (.spT (.lf 13555389 13555389) (.lf 14604996 14979063))) (.lf 19778433 19778433)) (.spT (.spC (.spT (.lf 13542291 13542291) (.lf 14590719 14964884)) (.spT (.lf 13529235 13529235) (.lf 14583602 14950649))) (.lf 19753140 19753140))) (.spC (.spT (.lf 24751616 24751616) (.lf 26865842 27590025)) (.spT (.lf 24727045 24727045) (.lf 26839631 27563815)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13516222 13516222) (.lf 14578359 14934700)) (.spT (.lf 13503251 13503251) (.lf 14557128 14927623))) (.lf 19728040 19728040)) (.spT (.spC (.spT (.lf 13490322 13490322) (.lf 14542974 14913552)) (.spT (.lf 13477435 13477435) (.lf 14528841 14899418))) (.lf 19703132 19703132))) (.spC (.spT (.lf 24702687 24702687) (.lf 26820522 27537335)) (.spT (.lf 24678538 24678538) (.lf 26781177 27497990)))) (.spT (.spC (.spT (.spC (.spT (.lf 13464590 13464590) (.lf 14517412 14886815)) (.spT (.lf 13451787 13451787) (.lf 14503242 14872645))) (.lf 19678414 19678414)) (.spT (.spC (.spT (.lf 13439025 13439025) (.lf 14496219 14858644)) (.spT (.lf 13426304 13426304) (.lf 14482069 14844494))) (.lf 19653884 19653884))) (.spC (.spT (.lf 24654598 24654598) (.lf 26781279 27484733)) (.spT (.lf 24630864 24630864) (.lf 26755100 27458554))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13413624 13413624) (.lf 14472192 14831726)) (.spT (.lf 13400985 13400985) (.lf 14451085 14817654))) (.lf 19629541 19629541)) (.spT (.spC (.spT (.lf 13388386 13388386) (.lf 14444029 14803655)) (.spT (.lf 13375828 13375828) (.lf 14429978 14796630))) (.lf 19605384 19605384))) (.spC (.spT (.lf 24607335 24607335) (.lf 26729023 27450103)) (.spT (.lf 24584009 24584009) (.lf 26702895 27423975)))) (.spT (.spC (.spT (.spC (.spT (.lf 13363311 13363311) (.lf 14422874 14775841)) (.spT (.lf 13350833 13350833) (.lf 14408844 14761811))) (.lf 19581409 19581409)) (.spT (.spC (.spT (.lf 13338395 13338395) (.lf 14394800 14761852)) (.spT (.lf 13325997 13325997) (.lf 14387792 14740827))) (.lf 19557617 19557617))) (.spC (.spT (.lf 24560883 24560883) (.lf 26676869 27397630)) (.spT (.lf 24537957 24537957) (.lf 26676869 27371553)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13313639 13313639) (.lf 14369973 14728834)) (.spT (.lf 13301320 13301320) (.lf 14362980 14714849))) (.lf 19534005 19534005)) (.spT (.spC (.spT (.lf 13289040 13289040) (.lf 14348967 14700904)) (.spT (.lf 13276800 13276800) (.lf 14334996 14686933))) (.lf 19510571 19510571))) (.spC (.spT (.lf 24515229 24515229) (.lf 26643918 27346293)) (.spT (.lf 24492696 24492696) (.lf 26617899 27320273)))) (.spT (.spC (.spT (.spC (.spT (.lf 13264598 13264598) (.lf 14320969 14673310)) (.spT (.lf 13252435 13252435) (.lf 14320969 14673310))) (.lf 19487315 19487315)) (.spT (.spC (.spT (.lf 13240310 13240310) (.lf 14306984 14663610)) (.spT (.lf 13228224 13228224) (.lf 14293053 14642714))) (.lf 19464234 19464234))) (.spC (.spT (.lf 24470358 24470358) (.lf 26604914 27294024)) (.spT (.lf 24448211 24448211) (.lf 26578946 27268056))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13216176 13216176) (.lf 14272136 14626721)) (.spT (.lf 13204166 13204166) (.lf 14265181 14619766))) (.lf 19441327 19441327)) (.spT (.spC (.spT (.lf 13192193 13192193) (.lf 14258192 14604669)) (.spT (.lf 13180259 13180259) (.lf 14244295 14597720))) (.lf 19418593 19418593))) (.spC (.spT (.lf 24426256 24426256) (.lf 26553002 27244241)) (.spT (.lf 24404490 24404490) (.lf 26540043 27231282)))) (.spT (.spC (.spT (.spC (.spT (.lf 13168362 13168362) (.lf 14230392 14584168)) (.spT (.lf 13156502 13156502) (.lf 14223453 14570291))) (.lf 19396029 19396029)) (.spT (.spC (.spT (.lf 13144680 13144680) (.lf 14209526 14556460)) (.spT (.lf 13132895 13132895) (.lf 14202598 14549532))) (.lf 19373636 19373636))) (.spC (.spT (.lf 24382911 24382911) (.lf 26514125 27205085)) (.spT (.lf 24361518 24361518) (.lf 26501191 27192151)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13121146 13121146) (.lf 14188761 14536003)) (.spT (.lf 13109434 13109434) (.lf 14174919 14522161))) (.lf 19351410 19351410)) (.spT (.spC (.spT (.lf 13097759 13097759) (.lf 14161035 14508373)) (.spT (.lf 13086120 13086120) (.lf 14154124 14501462))) (.lf 19329352 19329352))) (.spC (.spT (.lf 24340310 24340310) (.lf 26475298 27165958)) (.spT (.lf 24319285 24319285) (.lf 26462389 27140141)))) (.spT (.spC (.spT (.spC (.spT (.lf 13074518 13074518) (.lf 14140326 14485633)) (.spT (.lf 13062951 13062951) (.lf 14133424 14478732))) (.lf 19307458 19307458)) (.spT (.spC (.spT (.lf 13051421 13051421) (.lf 14119561 14466197)) (.spT (.lf 13039926 13039926) (.lf 14112670 14452415))) (.lf 19285728 19285728))) (.spC (.spT (.lf 24298440 24298440) (.lf 29289423 29289423)) (.spT (.lf 24277776 24277776) (.lf 29269823 29269823))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13028467 13028467) (.lf 14098942 14443433)) (.spT (.lf 13017044 13017044) (.lf 14085174 14429664))) (.lf 19264161 19264161)) (.spT (.spC (.spT (.lf 13005655 13005655) (.lf 14078229 14417164)) (.spT (.lf 12994302 12994302) (.lf 14064481 14410290))) (.lf 19242755 19242755))) (.spC (.spT (.lf 24257290 24257290) (.lf 26410655 27090245)) (.spT (.lf 24236980 24236980) (.lf 29231205 29231205)))) (.spT (.spC (.spT (.spC (.spT (.lf 12982984 12982984) (.lf 14057650 14396938)) (.spT (.lf 12971701 12971701) (.lf 14043922 14376346))) (.lf 19221509 19221509)) (.spT (.spC (.spT (.lf 12960453 12960453) (.lf 14030154 14368276)) (.spT (.lf 12949239 12949239) (.lf 14023296 14361419))) (.lf 19200421 19200421))) (.spC (.spT (.lf 24216846 24216846) (.lf 29212183 29212183)) (.spT (.lf 24196886 24196886) (.lf 29193350 29193350)))))) = true) :=
  ⟨c4_B0c_sub_119, c4_B0c_sub_120, c4_B0c_sub_121, c4_B0c_sub_122⟩
