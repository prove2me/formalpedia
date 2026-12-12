-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P11_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:35:57.917879+00:00
-- url     : https://prove2.me/submissions/bf546afe-2d98-442d-822c-1d4ac47929bb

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

private theorem c4_B0a_sub_168_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13511789 13511789) (.lf 16124893 16124893)) (.spT (.lf 13498418 13498418) (.lf 16112829 16112829))) (.spC (.spT (.lf 18737998 18737998) (.lf 19978598 20099450)) (.spT (.lf 18727240 18727240) (.lf 19978598 20089676)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_168_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13485112 13485112) (.lf 16100833 16100833)) (.spT (.lf 13471871 13471871) (.lf 16088905 16088905))) (.spC (.spT (.lf 18716554 18716554) (.lf 19959087 20079921)) (.spT (.lf 18705940 18705940) (.lf 19959087 20070156)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_168_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25267002 25267002) (.lf 30494516 30494516)) (.spT (.lf 25252181 25252181) (.lf 30484935 30484935))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_168_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13458694 13458694) (.lf 16077046 16077046)) (.spT (.lf 13445581 13445581) (.lf 16065253 16065253))) (.spC (.spT (.lf 18695397 18695397) (.lf 19949365 20066867)) (.spT (.lf 18684926 18684926) (.lf 19929865 20047366)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_168_p4 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13432531 13432531) (.lf 16053528 16053528)) (.spT (.lf 13419544 13419544) (.lf 16041870 16041870))) (.spC (.spT (.lf 18674526 18674526) (.lf 19929865 20047347)) (.spT (.lf 18664195 18664195) (.lf 19910383 20027865)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_168_p5 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25237682 25237682) (.lf 30475706 30475706)) (.spT (.lf 25223504 25223504) (.lf 30466826 30466826))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_168_p6 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13406621 13406621) (.lf 16030278 16030278)) (.spT (.lf 13393759 13393759) (.lf 16018752 16018752))) (.spC (.spT (.lf 18653935 18653935) (.lf 19906272 20017572)) (.spT (.lf 18643745 18643745) (.lf 19896547 20007847)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_168_p7 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13380960 13380960) (.lf 16007292 16007292)) (.spT (.lf 13368223 13368223) (.lf 15995897 15995897))) (.spC (.spT (.lf 18633623 18633623) (.lf 19886889 19999480)) (.spT (.lf 18623571 18623571) (.lf 19877174 19989765)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_168_p8 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25209642 25209642) (.lf 30458291 30458291)) (.spT (.lf 25196094 25196094) (.lf 30450099 30450099))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_168_p9 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13355547 13355547) (.lf 15984567 15984567)) (.spT (.lf 13342932 13342932) (.lf 15973302 15973302))) (.spC (.spT (.lf 18613587 18613587) (.lf 19867449 19980083)) (.spT (.lf 18603672 18603672) (.lf 19857744 19970378)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_168_p10 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13330378 13330378) (.lf 15962101 15962101)) (.spT (.lf 13317885 13317885) (.lf 15950964 15950964))) (.spC (.spT (.lf 18593824 18593824) (.lf 19848109 19966554)) (.spT (.lf 18584044 18584044) (.lf 19848109 19956863)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_168_p11 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25182857 25182857) (.lf 30442246 30442246)) (.spT (.lf 25169927 25169927) (.lf 30434728 30434728))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_168 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13511789 13511789) (.lf 16124893 16124893)) (.spT (.lf 13498418 13498418) (.lf 16112829 16112829))) (.spC (.spT (.lf 18737998 18737998) (.lf 19978598 20099450)) (.spT (.lf 18727240 18727240) (.lf 19978598 20089676)))) (.spT (.spC (.spT (.lf 13485112 13485112) (.lf 16100833 16100833)) (.spT (.lf 13471871 13471871) (.lf 16088905 16088905))) (.spC (.spT (.lf 18716554 18716554) (.lf 19959087 20079921)) (.spT (.lf 18705940 18705940) (.lf 19959087 20070156))))) (.spC (.spT (.lf 25267002 25267002) (.lf 30494516 30494516)) (.spT (.lf 25252181 25252181) (.lf 30484935 30484935)))) (.spT (.spC (.spT (.spC (.spT (.lf 13458694 13458694) (.lf 16077046 16077046)) (.spT (.lf 13445581 13445581) (.lf 16065253 16065253))) (.spC (.spT (.lf 18695397 18695397) (.lf 19949365 20066867)) (.spT (.lf 18684926 18684926) (.lf 19929865 20047366)))) (.spT (.spC (.spT (.lf 13432531 13432531) (.lf 16053528 16053528)) (.spT (.lf 13419544 13419544) (.lf 16041870 16041870))) (.spC (.spT (.lf 18674526 18674526) (.lf 19929865 20047347)) (.spT (.lf 18664195 18664195) (.lf 19910383 20027865))))) (.spC (.spT (.lf 25237682 25237682) (.lf 30475706 30475706)) (.spT (.lf 25223504 25223504) (.lf 30466826 30466826))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13406621 13406621) (.lf 16030278 16030278)) (.spT (.lf 13393759 13393759) (.lf 16018752 16018752))) (.spC (.spT (.lf 18653935 18653935) (.lf 19906272 20017572)) (.spT (.lf 18643745 18643745) (.lf 19896547 20007847)))) (.spT (.spC (.spT (.lf 13380960 13380960) (.lf 16007292 16007292)) (.spT (.lf 13368223 13368223) (.lf 15995897 15995897))) (.spC (.spT (.lf 18633623 18633623) (.lf 19886889 19999480)) (.spT (.lf 18623571 18623571) (.lf 19877174 19989765))))) (.spC (.spT (.lf 25209642 25209642) (.lf 30458291 30458291)) (.spT (.lf 25196094 25196094) (.lf 30450099 30450099)))) (.spT (.spC (.spT (.spC (.spT (.lf 13355547 13355547) (.lf 15984567 15984567)) (.spT (.lf 13342932 13342932) (.lf 15973302 15973302))) (.spC (.spT (.lf 18613587 18613587) (.lf 19867449 19980083)) (.spT (.lf 18603672 18603672) (.lf 19857744 19970378)))) (.spT (.spC (.spT (.lf 13330378 13330378) (.lf 15962101 15962101)) (.spT (.lf 13317885 13317885) (.lf 15950964 15950964))) (.spC (.spT (.lf 18593824 18593824) (.lf 19848109 19966554)) (.spT (.lf 18584044 18584044) (.lf 19848109 19956863))))) (.spC (.spT (.lf 25182857 25182857) (.lf 30442246 30442246)) (.spT (.lf 25169927 25169927) (.lf 30434728 30434728)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩) (by decide +kernel) c4_B0a_sub_168_p0 c4_B0a_sub_168_p1) c4_B0a_sub_168_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩) (by decide +kernel) c4_B0a_sub_168_p3 c4_B0a_sub_168_p4) c4_B0a_sub_168_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩) (by decide +kernel) c4_B0a_sub_168_p6 c4_B0a_sub_168_p7) c4_B0a_sub_168_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩) (by decide +kernel) c4_B0a_sub_168_p9 c4_B0a_sub_168_p10) c4_B0a_sub_168_p11)))

private theorem c4_B0a_sub_169_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13305451 13305451) (.lf 15939891 15939891)) (.spT (.lf 13293078 13293078) (.lf 15928881 15928881))) (.spC (.spT (.lf 18574331 18574331) (.lf 19828853 19944168)) (.spT (.lf 18564684 18564684) (.lf 19828853 19934491)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_169_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13280764 13280764) (.lf 15917934 15917934)) (.spT (.lf 13268509 13268509) (.lf 15907050 15907050))) (.spC (.spT (.lf 18555104 18555104) (.lf 19819176 19924800)) (.spT (.lf 18545591 18545591) (.lf 19809508 19924800)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_169_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25157301 25157301) (.lf 30427543 30427543)) (.spT (.lf 25144978 25144978) (.lf 30420688 30420688))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_169_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13256313 13256313) (.lf 15896228 15896228)) (.spT (.lf 13244175 13244175) (.lf 15885468 15885468))) (.spC (.spT (.lf 18536143 18536143) (.lf 19799831 19912571)) (.spT (.lf 18526761 18526761) (.lf 19790172 19902912)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_169_p4 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13232096 13232096) (.lf 15874770 15874770)) (.spT (.lf 13220075 13220075) (.lf 15864133 15864133))) (.spC (.spT (.lf 18517444 18517444) (.lf 19780495 19893212)) (.spT (.lf 18508191 18508191) (.lf 19770846 19883563)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_169_p5 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25132952 25132952) (.lf 30414159 30414159)) (.spT (.lf 25121223 25121223) (.lf 30407955 30407955))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_169_p6 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13208111 13208111) (.lf 15853557 15853557)) (.spT (.lf 13196204 13196204) (.lf 15843042 15843042))) (.spC (.spT (.lf 18499003 18499003) (.lf 19763485 19871702)) (.spT (.lf 18489880 18489880) (.lf 19753835 19862052)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_169_p7 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13184355 13184355) (.lf 15832587 15832587)) (.spT (.lf 13172562 13172562) (.lf 15822193 15822193))) (.spC (.spT (.lf 18480820 18480820) (.lf 19753853 19862054)) (.spT (.lf 18471824 18471824) (.lf 19744213 19852413)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_169_p8 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25109788 25109788) (.lf 30402071 30402071)) (.spT (.lf 25098642 25098642) (.lf 30396505 30396505))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_169_p9 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13160826 13160826) (.lf 15811858 15811858)) (.spT (.lf 13149145 13149145) (.lf 15801583 15801583))) (.spC (.spT (.lf 18462891 18462891) (.lf 19732133 19839841)) (.spT (.lf 18454021 18454021) (.lf 19722503 19830211)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_169_p10 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13137521 13137521) (.lf 15791367 15791367)) (.spT (.lf 13125952 13125952) (.lf 15781210 15781210))) (.spC (.spT (.lf 18445214 18445214) (.lf 19719969 19827660)) (.spT (.lf 18436468 18436468) (.lf 19710340 19818031)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_169_p11 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25087785 25087785) (.lf 30391254 30391254)) (.spT (.lf 25077213 25077213) (.lf 30386316 30386316))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_169 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13305451 13305451) (.lf 15939891 15939891)) (.spT (.lf 13293078 13293078) (.lf 15928881 15928881))) (.spC (.spT (.lf 18574331 18574331) (.lf 19828853 19944168)) (.spT (.lf 18564684 18564684) (.lf 19828853 19934491)))) (.spT (.spC (.spT (.lf 13280764 13280764) (.lf 15917934 15917934)) (.spT (.lf 13268509 13268509) (.lf 15907050 15907050))) (.spC (.spT (.lf 18555104 18555104) (.lf 19819176 19924800)) (.spT (.lf 18545591 18545591) (.lf 19809508 19924800))))) (.spC (.spT (.lf 25157301 25157301) (.lf 30427543 30427543)) (.spT (.lf 25144978 25144978) (.lf 30420688 30420688)))) (.spT (.spC (.spT (.spC (.spT (.lf 13256313 13256313) (.lf 15896228 15896228)) (.spT (.lf 13244175 13244175) (.lf 15885468 15885468))) (.spC (.spT (.lf 18536143 18536143) (.lf 19799831 19912571)) (.spT (.lf 18526761 18526761) (.lf 19790172 19902912)))) (.spT (.spC (.spT (.lf 13232096 13232096) (.lf 15874770 15874770)) (.spT (.lf 13220075 13220075) (.lf 15864133 15864133))) (.spC (.spT (.lf 18517444 18517444) (.lf 19780495 19893212)) (.spT (.lf 18508191 18508191) (.lf 19770846 19883563))))) (.spC (.spT (.lf 25132952 25132952) (.lf 30414159 30414159)) (.spT (.lf 25121223 25121223) (.lf 30407955 30407955))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13208111 13208111) (.lf 15853557 15853557)) (.spT (.lf 13196204 13196204) (.lf 15843042 15843042))) (.spC (.spT (.lf 18499003 18499003) (.lf 19763485 19871702)) (.spT (.lf 18489880 18489880) (.lf 19753835 19862052)))) (.spT (.spC (.spT (.lf 13184355 13184355) (.lf 15832587 15832587)) (.spT (.lf 13172562 13172562) (.lf 15822193 15822193))) (.spC (.spT (.lf 18480820 18480820) (.lf 19753853 19862054)) (.spT (.lf 18471824 18471824) (.lf 19744213 19852413))))) (.spC (.spT (.lf 25109788 25109788) (.lf 30402071 30402071)) (.spT (.lf 25098642 25098642) (.lf 30396505 30396505)))) (.spT (.spC (.spT (.spC (.spT (.lf 13160826 13160826) (.lf 15811858 15811858)) (.spT (.lf 13149145 13149145) (.lf 15801583 15801583))) (.spC (.spT (.lf 18462891 18462891) (.lf 19732133 19839841)) (.spT (.lf 18454021 18454021) (.lf 19722503 19830211)))) (.spT (.spC (.spT (.lf 13137521 13137521) (.lf 15791367 15791367)) (.spT (.lf 13125952 13125952) (.lf 15781210 15781210))) (.spC (.spT (.lf 18445214 18445214) (.lf 19719969 19827660)) (.spT (.lf 18436468 18436468) (.lf 19710340 19818031))))) (.spC (.spT (.lf 25087785 25087785) (.lf 30391254 30391254)) (.spT (.lf 25077213 25077213) (.lf 30386316 30386316)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩) (by decide +kernel) c4_B0a_sub_169_p0 c4_B0a_sub_169_p1) c4_B0a_sub_169_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩) (by decide +kernel) c4_B0a_sub_169_p3 c4_B0a_sub_169_p4) c4_B0a_sub_169_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩) (by decide +kernel) c4_B0a_sub_169_p6 c4_B0a_sub_169_p7) c4_B0a_sub_169_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩) (by decide +kernel) c4_B0a_sub_169_p9 c4_B0a_sub_169_p10) c4_B0a_sub_169_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13511789 13511789) (.lf 16124893 16124893)) (.spT (.lf 13498418 13498418) (.lf 16112829 16112829))) (.spC (.spT (.lf 18737998 18737998) (.lf 19978598 20099450)) (.spT (.lf 18727240 18727240) (.lf 19978598 20089676)))) (.spT (.spC (.spT (.lf 13485112 13485112) (.lf 16100833 16100833)) (.spT (.lf 13471871 13471871) (.lf 16088905 16088905))) (.spC (.spT (.lf 18716554 18716554) (.lf 19959087 20079921)) (.spT (.lf 18705940 18705940) (.lf 19959087 20070156))))) (.spC (.spT (.lf 25267002 25267002) (.lf 30494516 30494516)) (.spT (.lf 25252181 25252181) (.lf 30484935 30484935)))) (.spT (.spC (.spT (.spC (.spT (.lf 13458694 13458694) (.lf 16077046 16077046)) (.spT (.lf 13445581 13445581) (.lf 16065253 16065253))) (.spC (.spT (.lf 18695397 18695397) (.lf 19949365 20066867)) (.spT (.lf 18684926 18684926) (.lf 19929865 20047366)))) (.spT (.spC (.spT (.lf 13432531 13432531) (.lf 16053528 16053528)) (.spT (.lf 13419544 13419544) (.lf 16041870 16041870))) (.spC (.spT (.lf 18674526 18674526) (.lf 19929865 20047347)) (.spT (.lf 18664195 18664195) (.lf 19910383 20027865))))) (.spC (.spT (.lf 25237682 25237682) (.lf 30475706 30475706)) (.spT (.lf 25223504 25223504) (.lf 30466826 30466826))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13406621 13406621) (.lf 16030278 16030278)) (.spT (.lf 13393759 13393759) (.lf 16018752 16018752))) (.spC (.spT (.lf 18653935 18653935) (.lf 19906272 20017572)) (.spT (.lf 18643745 18643745) (.lf 19896547 20007847)))) (.spT (.spC (.spT (.lf 13380960 13380960) (.lf 16007292 16007292)) (.spT (.lf 13368223 13368223) (.lf 15995897 15995897))) (.spC (.spT (.lf 18633623 18633623) (.lf 19886889 19999480)) (.spT (.lf 18623571 18623571) (.lf 19877174 19989765))))) (.spC (.spT (.lf 25209642 25209642) (.lf 30458291 30458291)) (.spT (.lf 25196094 25196094) (.lf 30450099 30450099)))) (.spT (.spC (.spT (.spC (.spT (.lf 13355547 13355547) (.lf 15984567 15984567)) (.spT (.lf 13342932 13342932) (.lf 15973302 15973302))) (.spC (.spT (.lf 18613587 18613587) (.lf 19867449 19980083)) (.spT (.lf 18603672 18603672) (.lf 19857744 19970378)))) (.spT (.spC (.spT (.lf 13330378 13330378) (.lf 15962101 15962101)) (.spT (.lf 13317885 13317885) (.lf 15950964 15950964))) (.spC (.spT (.lf 18593824 18593824) (.lf 19848109 19966554)) (.spT (.lf 18584044 18584044) (.lf 19848109 19956863))))) (.spC (.spT (.lf 25182857 25182857) (.lf 30442246 30442246)) (.spT (.lf 25169927 25169927) (.lf 30434728 30434728)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13305451 13305451) (.lf 15939891 15939891)) (.spT (.lf 13293078 13293078) (.lf 15928881 15928881))) (.spC (.spT (.lf 18574331 18574331) (.lf 19828853 19944168)) (.spT (.lf 18564684 18564684) (.lf 19828853 19934491)))) (.spT (.spC (.spT (.lf 13280764 13280764) (.lf 15917934 15917934)) (.spT (.lf 13268509 13268509) (.lf 15907050 15907050))) (.spC (.spT (.lf 18555104 18555104) (.lf 19819176 19924800)) (.spT (.lf 18545591 18545591) (.lf 19809508 19924800))))) (.spC (.spT (.lf 25157301 25157301) (.lf 30427543 30427543)) (.spT (.lf 25144978 25144978) (.lf 30420688 30420688)))) (.spT (.spC (.spT (.spC (.spT (.lf 13256313 13256313) (.lf 15896228 15896228)) (.spT (.lf 13244175 13244175) (.lf 15885468 15885468))) (.spC (.spT (.lf 18536143 18536143) (.lf 19799831 19912571)) (.spT (.lf 18526761 18526761) (.lf 19790172 19902912)))) (.spT (.spC (.spT (.lf 13232096 13232096) (.lf 15874770 15874770)) (.spT (.lf 13220075 13220075) (.lf 15864133 15864133))) (.spC (.spT (.lf 18517444 18517444) (.lf 19780495 19893212)) (.spT (.lf 18508191 18508191) (.lf 19770846 19883563))))) (.spC (.spT (.lf 25132952 25132952) (.lf 30414159 30414159)) (.spT (.lf 25121223 25121223) (.lf 30407955 30407955))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13208111 13208111) (.lf 15853557 15853557)) (.spT (.lf 13196204 13196204) (.lf 15843042 15843042))) (.spC (.spT (.lf 18499003 18499003) (.lf 19763485 19871702)) (.spT (.lf 18489880 18489880) (.lf 19753835 19862052)))) (.spT (.spC (.spT (.lf 13184355 13184355) (.lf 15832587 15832587)) (.spT (.lf 13172562 13172562) (.lf 15822193 15822193))) (.spC (.spT (.lf 18480820 18480820) (.lf 19753853 19862054)) (.spT (.lf 18471824 18471824) (.lf 19744213 19852413))))) (.spC (.spT (.lf 25109788 25109788) (.lf 30402071 30402071)) (.spT (.lf 25098642 25098642) (.lf 30396505 30396505)))) (.spT (.spC (.spT (.spC (.spT (.lf 13160826 13160826) (.lf 15811858 15811858)) (.spT (.lf 13149145 13149145) (.lf 15801583 15801583))) (.spC (.spT (.lf 18462891 18462891) (.lf 19732133 19839841)) (.spT (.lf 18454021 18454021) (.lf 19722503 19830211)))) (.spT (.spC (.spT (.lf 13137521 13137521) (.lf 15791367 15791367)) (.spT (.lf 13125952 13125952) (.lf 15781210 15781210))) (.spC (.spT (.lf 18445214 18445214) (.lf 19719969 19827660)) (.spT (.lf 18436468 18436468) (.lf 19710340 19818031))))) (.spC (.spT (.lf 25087785 25087785) (.lf 30391254 30391254)) (.spT (.lf 25077213 25077213) (.lf 30386316 30386316)))))) = true) :=
  ⟨c4_B0a_sub_168, c4_B0a_sub_169⟩
