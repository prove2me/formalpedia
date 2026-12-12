-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P09_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:33:34.302054+00:00
-- url     : https://prove2.me/submissions/6aec774c-2042-4779-8000-bf539ad1b8ab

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

private theorem c4_B1a_sub_166_p0 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43348453 43348453) (.lf 48468601 49671608)) (.spT (.lf 43233342 43233342) (.lf 48350443 49506187))) (.spC (.spT (.lf 43120138 43120138) (.lf 48209113 49364995)) (.spT (.lf 43008814 43008814) (.lf 48115046 49247411)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_166_p1 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42899342 42899342) (.lf 47973715 49129917)) (.spT (.lf 42791695 42791695) (.lf 47880108 48989506))) (.spC (.spT (.lf 42685847 42685847) (.lf 47740153 48849551)) (.spT (.lf 42581770 42581770) (.lf 47647001 48756399)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_166_p2 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42479442 42479442) (.lf 47530834 48617109)) (.spT (.lf 42378836 42378836) (.lf 47438091 48501180))) (.spC (.spT (.lf 42279930 42279930) (.lf 47322264 48385217)) (.spT (.lf 42182699 42182699) (.lf 47229928 48246713)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_166_p3 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42087122 42087122) (.lf 47138218 48132413)) (.spT (.lf 41993175 41993175) (.lf 47046241 48017442))) (.spC (.spT (.lf 41900838 41900838) (.lf 46931605 47902807)) (.spT (.lf 41810090 41810090) (.lf 46840076 47811277)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_166_p4 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41720909 41720909) (.lf 46750780 47698861)) (.spT (.lf 41633276 41633276) (.lf 46659603 47584891))) (.spC (.spT (.lf 41547171 41547171) (.lf 46568505 47493781)) (.spT (.lf 41462576 41462576) (.lf 46477639 47380199)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_166_p5 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41379471 41379471) (.lf 46387237 47267236)) (.spT (.lf 41297838 41297838) (.lf 46296725 47176724))) (.spC (.spT (.lf 41217661 41217661) (.lf 46228919 47086278)) (.spT (.lf 41138921 41138921) (.lf 46138716 46973525)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_166_p6 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41061601 41061601) (.lf 46049262 46884454)) (.spT (.lf 40985686 40985686) (.lf 45981873 46794601))) (.spC (.spT (.lf 40911159 40911159) (.lf 45892152 46704881)) (.spT (.lf 40838005 40838005) (.lf 45824960 46615291)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_166_p7 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40766209 40766209) (.lf 45735643 46525919)) (.spT (.lf 40695755 40695755) (.lf 45668713 46436679))) (.spC (.spT (.lf 40626629 40626629) (.lf 45601782 46347482)) (.spT (.lf 40558817 40558817) (.lf 45535048 46280748)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_166 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43348453 43348453) (.lf 48468601 49671608)) (.spT (.lf 43233342 43233342) (.lf 48350443 49506187))) (.spC (.spT (.lf 43120138 43120138) (.lf 48209113 49364995)) (.spT (.lf 43008814 43008814) (.lf 48115046 49247411)))) (.spC (.spC (.spT (.lf 42899342 42899342) (.lf 47973715 49129917)) (.spT (.lf 42791695 42791695) (.lf 47880108 48989506))) (.spC (.spT (.lf 42685847 42685847) (.lf 47740153 48849551)) (.spT (.lf 42581770 42581770) (.lf 47647001 48756399))))) (.spC (.spC (.spC (.spT (.lf 42479442 42479442) (.lf 47530834 48617109)) (.spT (.lf 42378836 42378836) (.lf 47438091 48501180))) (.spC (.spT (.lf 42279930 42279930) (.lf 47322264 48385217)) (.spT (.lf 42182699 42182699) (.lf 47229928 48246713)))) (.spC (.spC (.spT (.lf 42087122 42087122) (.lf 47138218 48132413)) (.spT (.lf 41993175 41993175) (.lf 47046241 48017442))) (.spC (.spT (.lf 41900838 41900838) (.lf 46931605 47902807)) (.spT (.lf 41810090 41810090) (.lf 46840076 47811277)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41720909 41720909) (.lf 46750780 47698861)) (.spT (.lf 41633276 41633276) (.lf 46659603 47584891))) (.spC (.spT (.lf 41547171 41547171) (.lf 46568505 47493781)) (.spT (.lf 41462576 41462576) (.lf 46477639 47380199)))) (.spC (.spC (.spT (.lf 41379471 41379471) (.lf 46387237 47267236)) (.spT (.lf 41297838 41297838) (.lf 46296725 47176724))) (.spC (.spT (.lf 41217661 41217661) (.lf 46228919 47086278)) (.spT (.lf 41138921 41138921) (.lf 46138716 46973525))))) (.spC (.spC (.spC (.spT (.lf 41061601 41061601) (.lf 46049262 46884454)) (.spT (.lf 40985686 40985686) (.lf 45981873 46794601))) (.spC (.spT (.lf 40911159 40911159) (.lf 45892152 46704881)) (.spT (.lf 40838005 40838005) (.lf 45824960 46615291)))) (.spC (.spC (.spT (.lf 40766209 40766209) (.lf 45735643 46525919)) (.spT (.lf 40695755 40695755) (.lf 45668713 46436679))) (.spC (.spT (.lf 40626629 40626629) (.lf 45601782 46347482)) (.spT (.lf 40558817 40558817) (.lf 45535048 46280748))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B1a_sub_166_p0 c4_B1a_sub_166_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B1a_sub_166_p2 c4_B1a_sub_166_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B1a_sub_166_p4 c4_B1a_sub_166_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B1a_sub_166_p6 c4_B1a_sub_166_p7)))

private theorem c4_B1a_sub_167_p0 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 71269842 73161689) (.lf 95695460 95695460)) (.spT (.lf 70922861 72735713) (.lf 95194964 95194964))) (.spC (.spT (.lf 70667716 72322411) (.lf 94710966 94710966)) (.spT (.lf 70232950 71889204) (.lf 94242987 94242987)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_167_p1 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69893579 71551673) (.lf 93790572 93790572)) (.spT (.lf 69620824 71200987) (.lf 93353287 93353287))) (.spC (.spT (.lf 69350054 70852740) (.lf 92930720 92930720)) (.spT (.lf 69046183 70511048) (.lf 92522481 92522481)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_167_p2 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68742892 70172178) (.lf 92128195 92128195)) (.spT (.lf 68474889 69982874) (.lf 91747510 91747510))) (.spC (.spT (.lf 68240875 69555926) (.lf 91380087 91380087)) (.spT (.lf 68008085 69401185) (.lf 91025607 91025607)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_167_p3 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67777671 69132569) (.lf 90683764 90683764)) (.spT (.lf 68363220 68363220) (.lf 90354267 90354267))) (.spC (.spT (.lf 68123052 68123052) (.lf 90036842 90036842)) (.spT (.lf 67891817 67891817) (.lf 89731224 89731224)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_167 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 71269842 73161689) (.lf 95695460 95695460)) (.spT (.lf 70922861 72735713) (.lf 95194964 95194964))) (.spC (.spT (.lf 70667716 72322411) (.lf 94710966 94710966)) (.spT (.lf 70232950 71889204) (.lf 94242987 94242987)))) (.spC (.spC (.spT (.lf 69893579 71551673) (.lf 93790572 93790572)) (.spT (.lf 69620824 71200987) (.lf 93353287 93353287))) (.spC (.spT (.lf 69350054 70852740) (.lf 92930720 92930720)) (.spT (.lf 69046183 70511048) (.lf 92522481 92522481))))) (.spC (.spC (.spC (.spT (.lf 68742892 70172178) (.lf 92128195 92128195)) (.spT (.lf 68474889 69982874) (.lf 91747510 91747510))) (.spC (.spT (.lf 68240875 69555926) (.lf 91380087 91380087)) (.spT (.lf 68008085 69401185) (.lf 91025607 91025607)))) (.spC (.spC (.spT (.lf 67777671 69132569) (.lf 90683764 90683764)) (.spT (.lf 68363220 68363220) (.lf 90354267 90354267))) (.spC (.spT (.lf 68123052 68123052) (.lf 90036842 90036842)) (.spT (.lf 67891817 67891817) (.lf 89731224 89731224)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B1a_sub_167_p0 c4_B1a_sub_167_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B1a_sub_167_p2 c4_B1a_sub_167_p3))

private theorem c4_B1a_sub_168_p0 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 118986483 118986483) (.lf 128362646 132094076)) (.spT (.lf 118364173 118364173) (.lf 127737097 131343417))) (.lf 176746742 176746742)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_168_p1 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 117762376 117762376) (.lf 127113982 130683317)) (.spT (.lf 117180498 117180498) (.lf 126494518 129939960))) (.lf 174953934 174953934)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_168_p2 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 116617971 116617971) (.lf 125945651 129273959)) (.spT (.lf 116074256 116074256) (.lf 125392989 128598483))) (.lf 173278119 173278119)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_168_p3 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 115548842 115548842) (.lf 124904956 128033600)) (.spT (.lf 115041242 115041242) (.lf 124417997 127364032))) (.lf 171712875 171712875)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_168_p4 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114550993 114550993) (.lf 123872271 126794483)) (.spT (.lf 114077654 114077654) (.lf 123449498 126311315))) (.lf 170252392 170252392)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_168_p5 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113620806 113620806) (.lf 122984466 125699281)) (.spT (.lf 113180049 113180049) (.lf 122506160 125161187))) (.lf 168891418 168891418)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_168_p6 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112755006 112755006) (.lf 122072853 124690167)) (.spT (.lf 112345314 112345314) (.lf 121715567 124213785))) (.lf 167625196 167625196)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_168_p7 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111950631 111950631) (.lf 121300616 123662682)) (.spT (.lf 111570630 111570630) (.lf 120945590 123248485))) (.lf 166449422 166449422)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_168 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 118986483 118986483) (.lf 128362646 132094076)) (.spT (.lf 118364173 118364173) (.lf 127737097 131343417))) (.lf 176746742 176746742)) (.spT (.spC (.spT (.lf 117762376 117762376) (.lf 127113982 130683317)) (.spT (.lf 117180498 117180498) (.lf 126494518 129939960))) (.lf 174953934 174953934))) (.spC (.spT (.spC (.spT (.lf 116617971 116617971) (.lf 125945651 129273959)) (.spT (.lf 116074256 116074256) (.lf 125392989 128598483))) (.lf 173278119 173278119)) (.spT (.spC (.spT (.lf 115548842 115548842) (.lf 124904956 128033600)) (.spT (.lf 115041242 115041242) (.lf 124417997 127364032))) (.lf 171712875 171712875)))) (.spC (.spC (.spT (.spC (.spT (.lf 114550993 114550993) (.lf 123872271 126794483)) (.spT (.lf 114077654 114077654) (.lf 123449498 126311315))) (.lf 170252392 170252392)) (.spT (.spC (.spT (.lf 113620806 113620806) (.lf 122984466 125699281)) (.spT (.lf 113180049 113180049) (.lf 122506160 125161187))) (.lf 168891418 168891418))) (.spC (.spT (.spC (.spT (.lf 112755006 112755006) (.lf 122072853 124690167)) (.spT (.lf 112345314 112345314) (.lf 121715567 124213785))) (.lf 167625196 167625196)) (.spT (.spC (.spT (.lf 111950631 111950631) (.lf 121300616 123662682)) (.spT (.lf 111570630 111570630) (.lf 120945590 123248485))) (.lf 166449422 166449422))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B1a_sub_168_p0 c4_B1a_sub_168_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B1a_sub_168_p2 c4_B1a_sub_168_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B1a_sub_168_p4 c4_B1a_sub_168_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B1a_sub_168_p6 c4_B1a_sub_168_p7)))

private theorem c4_B1a_sub_169_p0 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 223205956 223205956) (.lf 241065597 249523885)) (.spT (.lf 220941894 220941894) (.lf 238720601 246709889))) (.lf 337603993 337603993)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_169_p1 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 218825579 218825579) (.lf 236860964 244246768)) (.spT (.lf 216848898 216848898) (.lf 234787279 241712264))) (.lf 331165779 331165779)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_169_p2 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 215004517 215004517) (.lf 232895653 239535126)) (.spT (.lf 213285801 213285801) (.lf 231309787 237496156))) (.lf 325555003 325555003)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_169_p3 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 211686743 211686743) (.lf 229592209 235450491)) (.spT (.lf 210201907 210201907) (.lf 228249565 233660299))) (.lf 320690642 320690642)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_169 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 223205956 223205956) (.lf 241065597 249523885)) (.spT (.lf 220941894 220941894) (.lf 238720601 246709889))) (.lf 337603993 337603993)) (.spT (.spC (.spT (.lf 218825579 218825579) (.lf 236860964 244246768)) (.spT (.lf 216848898 216848898) (.lf 234787279 241712264))) (.lf 331165779 331165779))) (.spC (.spT (.spC (.spT (.lf 215004517 215004517) (.lf 232895653 239535126)) (.spT (.lf 213285801 213285801) (.lf 231309787 237496156))) (.lf 325555003 325555003)) (.spT (.spC (.spT (.lf 211686743 211686743) (.lf 229592209 235450491)) (.spT (.lf 210201907 210201907) (.lf 228249565 233660299))) (.lf 320690642 320690642)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B1a_sub_169_p0 c4_B1a_sub_169_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B1a_sub_169_p2 c4_B1a_sub_169_p3))

private theorem c4_B1a_sub_170_p0 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 417824504 435724203) (.lf 462043512 482650497)) (.spT (.lf 410565005 426281802) (.lf 454015729 472392775))) (.spC (.lf 628747583 663331623) (.lf 628747583 663331623))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_170_p1 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 404511237 418125465) (.lf 447321282 463556533)) (.spT (.lf 399002330 411773478) (.lf 441229358 455724059))) (.spC (.lf 612673507 636612302) (.lf 612673507 636612302))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_170 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 417824504 435724203) (.lf 462043512 482650497)) (.spT (.lf 410565005 426281802) (.lf 454015729 472392775))) (.spC (.lf 628747583 663331623) (.lf 628747583 663331623))) (.spT (.spC (.spT (.lf 404511237 418125465) (.lf 447321282 463556533)) (.spT (.lf 399002330 411773478) (.lf 441229358 455724059))) (.spC (.lf 612673507 636612302) (.lf 612673507 636612302)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B1a_sub_170_p0 c4_B1a_sub_170_p1)

theorem c4_B1a_sub_171 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 798124901 845626309) (.lf 959813997 1027956566)) (.spT (.lf 776636923 812560756) (.lf 935646637 988308336))) (.spC (.lf 1180274536 1273161016) (.spT (.lf 1093288361 1160889418) (.lf 1171053642 1247803555)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_172_p0 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.lf 1481117201 1614342829) (.lf 1481117201 1614342829)) (.spC (.lf 1759617871 1943479984) (.lf 1759617871 1943479984))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_172_p1 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 2038984305 2314661995) (.lf 2015366726 2259554311)) (.spC (.spT (.lf 2274669996 2619338243) (.lf 2331293100 2694835715)) (.lf 2253698476 2556423683))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_172 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1481117201 1614342829) (.lf 1481117201 1614342829)) (.spC (.lf 1759617871 1943479984) (.lf 1759617871 1943479984))) (.spT (.spC (.lf 2038984305 2314661995) (.lf 2015366726 2259554311)) (.spC (.spT (.lf 2274669996 2619338243) (.lf 2331293100 2694835715)) (.lf 2253698476 2556423683)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B1a_sub_172_p0 c4_B1a_sub_172_p1)

theorem c4_B1a_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43348453 43348453) (.lf 48468601 49671608)) (.spT (.lf 43233342 43233342) (.lf 48350443 49506187))) (.spC (.spT (.lf 43120138 43120138) (.lf 48209113 49364995)) (.spT (.lf 43008814 43008814) (.lf 48115046 49247411)))) (.spC (.spC (.spT (.lf 42899342 42899342) (.lf 47973715 49129917)) (.spT (.lf 42791695 42791695) (.lf 47880108 48989506))) (.spC (.spT (.lf 42685847 42685847) (.lf 47740153 48849551)) (.spT (.lf 42581770 42581770) (.lf 47647001 48756399))))) (.spC (.spC (.spC (.spT (.lf 42479442 42479442) (.lf 47530834 48617109)) (.spT (.lf 42378836 42378836) (.lf 47438091 48501180))) (.spC (.spT (.lf 42279930 42279930) (.lf 47322264 48385217)) (.spT (.lf 42182699 42182699) (.lf 47229928 48246713)))) (.spC (.spC (.spT (.lf 42087122 42087122) (.lf 47138218 48132413)) (.spT (.lf 41993175 41993175) (.lf 47046241 48017442))) (.spC (.spT (.lf 41900838 41900838) (.lf 46931605 47902807)) (.spT (.lf 41810090 41810090) (.lf 46840076 47811277)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41720909 41720909) (.lf 46750780 47698861)) (.spT (.lf 41633276 41633276) (.lf 46659603 47584891))) (.spC (.spT (.lf 41547171 41547171) (.lf 46568505 47493781)) (.spT (.lf 41462576 41462576) (.lf 46477639 47380199)))) (.spC (.spC (.spT (.lf 41379471 41379471) (.lf 46387237 47267236)) (.spT (.lf 41297838 41297838) (.lf 46296725 47176724))) (.spC (.spT (.lf 41217661 41217661) (.lf 46228919 47086278)) (.spT (.lf 41138921 41138921) (.lf 46138716 46973525))))) (.spC (.spC (.spC (.spT (.lf 41061601 41061601) (.lf 46049262 46884454)) (.spT (.lf 40985686 40985686) (.lf 45981873 46794601))) (.spC (.spT (.lf 40911159 40911159) (.lf 45892152 46704881)) (.spT (.lf 40838005 40838005) (.lf 45824960 46615291)))) (.spC (.spC (.spT (.lf 40766209 40766209) (.lf 45735643 46525919)) (.spT (.lf 40695755 40695755) (.lf 45668713 46436679))) (.spC (.spT (.lf 40626629 40626629) (.lf 45601782 46347482)) (.spT (.lf 40558817 40558817) (.lf 45535048 46280748))))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 71269842 73161689) (.lf 95695460 95695460)) (.spT (.lf 70922861 72735713) (.lf 95194964 95194964))) (.spC (.spT (.lf 70667716 72322411) (.lf 94710966 94710966)) (.spT (.lf 70232950 71889204) (.lf 94242987 94242987)))) (.spC (.spC (.spT (.lf 69893579 71551673) (.lf 93790572 93790572)) (.spT (.lf 69620824 71200987) (.lf 93353287 93353287))) (.spC (.spT (.lf 69350054 70852740) (.lf 92930720 92930720)) (.spT (.lf 69046183 70511048) (.lf 92522481 92522481))))) (.spC (.spC (.spC (.spT (.lf 68742892 70172178) (.lf 92128195 92128195)) (.spT (.lf 68474889 69982874) (.lf 91747510 91747510))) (.spC (.spT (.lf 68240875 69555926) (.lf 91380087 91380087)) (.spT (.lf 68008085 69401185) (.lf 91025607 91025607)))) (.spC (.spC (.spT (.lf 67777671 69132569) (.lf 90683764 90683764)) (.spT (.lf 68363220 68363220) (.lf 90354267 90354267))) (.spC (.spT (.lf 68123052 68123052) (.lf 90036842 90036842)) (.spT (.lf 67891817 67891817) (.lf 89731224 89731224)))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 118986483 118986483) (.lf 128362646 132094076)) (.spT (.lf 118364173 118364173) (.lf 127737097 131343417))) (.lf 176746742 176746742)) (.spT (.spC (.spT (.lf 117762376 117762376) (.lf 127113982 130683317)) (.spT (.lf 117180498 117180498) (.lf 126494518 129939960))) (.lf 174953934 174953934))) (.spC (.spT (.spC (.spT (.lf 116617971 116617971) (.lf 125945651 129273959)) (.spT (.lf 116074256 116074256) (.lf 125392989 128598483))) (.lf 173278119 173278119)) (.spT (.spC (.spT (.lf 115548842 115548842) (.lf 124904956 128033600)) (.spT (.lf 115041242 115041242) (.lf 124417997 127364032))) (.lf 171712875 171712875)))) (.spC (.spC (.spT (.spC (.spT (.lf 114550993 114550993) (.lf 123872271 126794483)) (.spT (.lf 114077654 114077654) (.lf 123449498 126311315))) (.lf 170252392 170252392)) (.spT (.spC (.spT (.lf 113620806 113620806) (.lf 122984466 125699281)) (.spT (.lf 113180049 113180049) (.lf 122506160 125161187))) (.lf 168891418 168891418))) (.spC (.spT (.spC (.spT (.lf 112755006 112755006) (.lf 122072853 124690167)) (.spT (.lf 112345314 112345314) (.lf 121715567 124213785))) (.lf 167625196 167625196)) (.spT (.spC (.spT (.lf 111950631 111950631) (.lf 121300616 123662682)) (.spT (.lf 111570630 111570630) (.lf 120945590 123248485))) (.lf 166449422 166449422))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 223205956 223205956) (.lf 241065597 249523885)) (.spT (.lf 220941894 220941894) (.lf 238720601 246709889))) (.lf 337603993 337603993)) (.spT (.spC (.spT (.lf 218825579 218825579) (.lf 236860964 244246768)) (.spT (.lf 216848898 216848898) (.lf 234787279 241712264))) (.lf 331165779 331165779))) (.spC (.spT (.spC (.spT (.lf 215004517 215004517) (.lf 232895653 239535126)) (.spT (.lf 213285801 213285801) (.lf 231309787 237496156))) (.lf 325555003 325555003)) (.spT (.spC (.spT (.lf 211686743 211686743) (.lf 229592209 235450491)) (.spT (.lf 210201907 210201907) (.lf 228249565 233660299))) (.lf 320690642 320690642)))) = true) ∧
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 417824504 435724203) (.lf 462043512 482650497)) (.spT (.lf 410565005 426281802) (.lf 454015729 472392775))) (.spC (.lf 628747583 663331623) (.lf 628747583 663331623))) (.spT (.spC (.spT (.lf 404511237 418125465) (.lf 447321282 463556533)) (.spT (.lf 399002330 411773478) (.lf 441229358 455724059))) (.spC (.lf 612673507 636612302) (.lf 612673507 636612302)))) = true) ∧
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 798124901 845626309) (.lf 959813997 1027956566)) (.spT (.lf 776636923 812560756) (.lf 935646637 988308336))) (.spC (.lf 1180274536 1273161016) (.spT (.lf 1093288361 1160889418) (.lf 1171053642 1247803555)))) = true) ∧
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1481117201 1614342829) (.lf 1481117201 1614342829)) (.spC (.lf 1759617871 1943479984) (.lf 1759617871 1943479984))) (.spT (.spC (.lf 2038984305 2314661995) (.lf 2015366726 2259554311)) (.spC (.spT (.lf 2274669996 2619338243) (.lf 2331293100 2694835715)) (.lf 2253698476 2556423683)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B1a_sub_166, c4_B1a_sub_167, c4_B1a_sub_168, c4_B1a_sub_169, c4_B1a_sub_170, c4_B1a_sub_171, c4_B1a_sub_172, c4_B1a_bot_s2_1⟩
