-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P09_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:40:12.738315+00:00
-- url     : https://prove2.me/submissions/9681bcc0-f193-484b-85bd-05cd10aab7a1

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

private theorem c4_B0a_sub_138_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13386809 13386809) (.lf 15850225 15850225)) (.spT (.lf 13373963 13373963) (.lf 15837564 15837564))) (.spC (.spT (.lf 18313641 18313641) (.lf 19464595 19621978)) (.spT (.lf 18301166 18301166) (.lf 19455091 19612474)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_138_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13361158 13361158) (.lf 15824947 15824947)) (.spT (.lf 13348394 13348394) (.lf 15812374 15812374))) (.spC (.spT (.lf 18288737 18288737) (.lf 19445545 19602886)) (.spT (.lf 18276354 18276354) (.lf 19426564 19583906)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_138_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24466168 24466168) (.lf 29393185 29393185)) (.spT (.lf 24442251 24442251) (.lf 29370020 29370020))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_138_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13335672 13335672) (.lf 15799845 15799845)) (.spT (.lf 13322991 13322991) (.lf 15787359 15787359))) (.spC (.spT (.lf 18264017 18264017) (.lf 19417106 19574534)) (.spT (.lf 18251726 18251726) (.lf 19407630 19565057)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_138_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13310351 13310351) (.lf 15774916 15774916)) (.spT (.lf 13297752 13297752) (.lf 15762516 15762516))) (.spC (.spT (.lf 18239480 18239480) (.lf 19388622 19546007)) (.spT (.lf 18227279 18227279) (.lf 19379159 19536545)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_138_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24418540 24418540) (.lf 29347079 29347079)) (.spT (.lf 24395033 24395033) (.lf 29324361 29324361))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_138_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13285194 13285194) (.lf 15750159 15750159)) (.spT (.lf 13272676 13272676) (.lf 15737844 15737844))) (.spC (.spT (.lf 18215124 18215124) (.lf 19369747 19517745)) (.spT (.lf 18203013 18203013) (.lf 19360299 19517745)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_138_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13260198 13260198) (.lf 15725572 15725572)) (.spT (.lf 13247760 13247760) (.lf 15713343 15713343))) (.spC (.spT (.lf 18190947 18190947) (.lf 19341346 19498764)) (.spT (.lf 18178925 18178925) (.lf 19331907 19489325)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_138_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24371730 24371730) (.lf 29301863 29301863)) (.spT (.lf 24348627 24348627) (.lf 29279583 29279583))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_138_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13235362 13235362) (.lf 15701155 15701155)) (.spT (.lf 13223004 13223004) (.lf 15689009 15689009))) (.spC (.spT (.lf 18166948 18166948) (.lf 19319542 19467426)) (.spT (.lf 18155015 18155015) (.lf 19310118 19467426)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_138_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13210685 13210685) (.lf 15676905 15676905)) (.spT (.lf 13198406 13198406) (.lf 15664843 15664843))) (.spC (.spT (.lf 18143125 18143125) (.lf 19310118 19457974)) (.spT (.lf 18131279 18131279) (.lf 19281887 19439154)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_138_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24325723 24325723) (.lf 29257520 29257520)) (.spT (.lf 24303016 24303016) (.lf 29235672 29235672))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_138 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13386809 13386809) (.lf 15850225 15850225)) (.spT (.lf 13373963 13373963) (.lf 15837564 15837564))) (.spC (.spT (.lf 18313641 18313641) (.lf 19464595 19621978)) (.spT (.lf 18301166 18301166) (.lf 19455091 19612474)))) (.spT (.spC (.spT (.lf 13361158 13361158) (.lf 15824947 15824947)) (.spT (.lf 13348394 13348394) (.lf 15812374 15812374))) (.spC (.spT (.lf 18288737 18288737) (.lf 19445545 19602886)) (.spT (.lf 18276354 18276354) (.lf 19426564 19583906))))) (.spC (.spT (.lf 24466168 24466168) (.lf 29393185 29393185)) (.spT (.lf 24442251 24442251) (.lf 29370020 29370020)))) (.spT (.spC (.spT (.spC (.spT (.lf 13335672 13335672) (.lf 15799845 15799845)) (.spT (.lf 13322991 13322991) (.lf 15787359 15787359))) (.spC (.spT (.lf 18264017 18264017) (.lf 19417106 19574534)) (.spT (.lf 18251726 18251726) (.lf 19407630 19565057)))) (.spT (.spC (.spT (.lf 13310351 13310351) (.lf 15774916 15774916)) (.spT (.lf 13297752 13297752) (.lf 15762516 15762516))) (.spC (.spT (.lf 18239480 18239480) (.lf 19388622 19546007)) (.spT (.lf 18227279 18227279) (.lf 19379159 19536545))))) (.spC (.spT (.lf 24418540 24418540) (.lf 29347079 29347079)) (.spT (.lf 24395033 24395033) (.lf 29324361 29324361))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13285194 13285194) (.lf 15750159 15750159)) (.spT (.lf 13272676 13272676) (.lf 15737844 15737844))) (.spC (.spT (.lf 18215124 18215124) (.lf 19369747 19517745)) (.spT (.lf 18203013 18203013) (.lf 19360299 19517745)))) (.spT (.spC (.spT (.lf 13260198 13260198) (.lf 15725572 15725572)) (.spT (.lf 13247760 13247760) (.lf 15713343 15713343))) (.spC (.spT (.lf 18190947 18190947) (.lf 19341346 19498764)) (.spT (.lf 18178925 18178925) (.lf 19331907 19489325))))) (.spC (.spT (.lf 24371730 24371730) (.lf 29301863 29301863)) (.spT (.lf 24348627 24348627) (.lf 29279583 29279583)))) (.spT (.spC (.spT (.spC (.spT (.lf 13235362 13235362) (.lf 15701155 15701155)) (.spT (.lf 13223004 13223004) (.lf 15689009 15689009))) (.spC (.spT (.lf 18166948 18166948) (.lf 19319542 19467426)) (.spT (.lf 18155015 18155015) (.lf 19310118 19467426)))) (.spT (.spC (.spT (.lf 13210685 13210685) (.lf 15676905 15676905)) (.spT (.lf 13198406 13198406) (.lf 15664843 15664843))) (.spC (.spT (.lf 18143125 18143125) (.lf 19310118 19457974)) (.spT (.lf 18131279 18131279) (.lf 19281887 19439154))))) (.spC (.spT (.lf 24325723 24325723) (.lf 29257520 29257520)) (.spT (.lf 24303016 24303016) (.lf 29235672 29235672)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩) (by decide +kernel) c4_B0a_sub_138_p0 c4_B0a_sub_138_p1) c4_B0a_sub_138_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩) (by decide +kernel) c4_B0a_sub_138_p3 c4_B0a_sub_138_p4) c4_B0a_sub_138_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩) (by decide +kernel) c4_B0a_sub_138_p6 c4_B0a_sub_138_p7) c4_B0a_sub_138_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩) (by decide +kernel) c4_B0a_sub_138_p9 c4_B0a_sub_138_p10) c4_B0a_sub_138_p11)))

private theorem c4_B0a_sub_139_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13186166 13186166) (.lf 15652821 15652821)) (.spT (.lf 13173965 13173965) (.lf 15640841 15640841))) (.spC (.spT (.lf 18119477 18119477) (.lf 19275826 19432606)) (.spT (.lf 18107717 18107717) (.lf 19266414 19423194)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_139_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13161803 13161803) (.lf 15628902 15628902)) (.spT (.lf 13149679 13149679) (.lf 15617004 15617004))) (.spC (.spT (.lf 18096001 18096001) (.lf 19257029 19408965)) (.spT (.lf 18084328 18084328) (.lf 19238233 19390169)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_139_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24280505 24280505) (.lf 29214036 29214036)) (.spT (.lf 24258188 24258188) (.lf 29192611 29192611))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_139_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13137594 13137594) (.lf 15605146 15605146)) (.spT (.lf 13125548 13125548) (.lf 15593329 15593329))) (.spC (.spT (.lf 18072698 18072698) (.lf 19228835 19379068)) (.spT (.lf 18061110 18061110) (.lf 19219446 19369679)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_139_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13113539 13113539) (.lf 15581552 15581552)) (.spT (.lf 13101569 13101569) (.lf 15569815 15569815))) (.spC (.spT (.lf 18049564 18049564) (.lf 19205235 19355465)) (.spT (.lf 18038061 18038061) (.lf 19195849 19346078)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_139_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24236064 24236064) (.lf 29171396 29171396)) (.spT (.lf 24214129 24214129) (.lf 29150387 29150387))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_139_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13089636 13089636) (.lf 15558117 15558117)) (.spT (.lf 13077741 13077741) (.lf 15546460 15546460))) (.spC (.spT (.lf 18026599 18026599) (.lf 19181880 19332155)) (.spT (.lf 18015179 18015179) (.lf 19172518 19322793)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_139_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13065883 13065883) (.lf 15534842 15534842)) (.spT (.lf 13054063 13054063) (.lf 15523264 15523264))) (.spC (.spT (.lf 18003801 18003801) (.lf 19158311 19308581)) (.spT (.lf 17992464 17992464) (.lf 19148952 19299222)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_139_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24192384 24192384) (.lf 29129584 29129584)) (.spT (.lf 24170826 24170826) (.lf 29108985 29108985))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_139_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13042280 13042280) (.lf 15511724 15511724)) (.spT (.lf 13030534 13030534) (.lf 15500224 15500224))) (.spC (.spT (.lf 17981169 17981169) (.lf 19135109 19293725)) (.spT (.lf 17969915 17969915) (.lf 19125774 19275056)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_139_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13018825 13018825) (.lf 15488763 15488763)) (.spT (.lf 13007152 13007152) (.lf 15477340 15477340))) (.spC (.spT (.lf 17958701 17958701) (.lf 19120947 19272573)) (.spT (.lf 17947528 17947528) (.lf 19102265 19253891)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_139_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24149454 24149454) (.lf 29088589 29088589)) (.spT (.lf 24128266 24128266) (.lf 29068392 29068392))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_139 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13186166 13186166) (.lf 15652821 15652821)) (.spT (.lf 13173965 13173965) (.lf 15640841 15640841))) (.spC (.spT (.lf 18119477 18119477) (.lf 19275826 19432606)) (.spT (.lf 18107717 18107717) (.lf 19266414 19423194)))) (.spT (.spC (.spT (.lf 13161803 13161803) (.lf 15628902 15628902)) (.spT (.lf 13149679 13149679) (.lf 15617004 15617004))) (.spC (.spT (.lf 18096001 18096001) (.lf 19257029 19408965)) (.spT (.lf 18084328 18084328) (.lf 19238233 19390169))))) (.spC (.spT (.lf 24280505 24280505) (.lf 29214036 29214036)) (.spT (.lf 24258188 24258188) (.lf 29192611 29192611)))) (.spT (.spC (.spT (.spC (.spT (.lf 13137594 13137594) (.lf 15605146 15605146)) (.spT (.lf 13125548 13125548) (.lf 15593329 15593329))) (.spC (.spT (.lf 18072698 18072698) (.lf 19228835 19379068)) (.spT (.lf 18061110 18061110) (.lf 19219446 19369679)))) (.spT (.spC (.spT (.lf 13113539 13113539) (.lf 15581552 15581552)) (.spT (.lf 13101569 13101569) (.lf 15569815 15569815))) (.spC (.spT (.lf 18049564 18049564) (.lf 19205235 19355465)) (.spT (.lf 18038061 18038061) (.lf 19195849 19346078))))) (.spC (.spT (.lf 24236064 24236064) (.lf 29171396 29171396)) (.spT (.lf 24214129 24214129) (.lf 29150387 29150387))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13089636 13089636) (.lf 15558117 15558117)) (.spT (.lf 13077741 13077741) (.lf 15546460 15546460))) (.spC (.spT (.lf 18026599 18026599) (.lf 19181880 19332155)) (.spT (.lf 18015179 18015179) (.lf 19172518 19322793)))) (.spT (.spC (.spT (.lf 13065883 13065883) (.lf 15534842 15534842)) (.spT (.lf 13054063 13054063) (.lf 15523264 15523264))) (.spC (.spT (.lf 18003801 18003801) (.lf 19158311 19308581)) (.spT (.lf 17992464 17992464) (.lf 19148952 19299222))))) (.spC (.spT (.lf 24192384 24192384) (.lf 29129584 29129584)) (.spT (.lf 24170826 24170826) (.lf 29108985 29108985)))) (.spT (.spC (.spT (.spC (.spT (.lf 13042280 13042280) (.lf 15511724 15511724)) (.spT (.lf 13030534 13030534) (.lf 15500224 15500224))) (.spC (.spT (.lf 17981169 17981169) (.lf 19135109 19293725)) (.spT (.lf 17969915 17969915) (.lf 19125774 19275056)))) (.spT (.spC (.spT (.lf 13018825 13018825) (.lf 15488763 15488763)) (.spT (.lf 13007152 13007152) (.lf 15477340 15477340))) (.spC (.spT (.lf 17958701 17958701) (.lf 19120947 19272573)) (.spT (.lf 17947528 17947528) (.lf 19102265 19253891))))) (.spC (.spT (.lf 24149454 24149454) (.lf 29088589 29088589)) (.spT (.lf 24128266 24128266) (.lf 29068392 29068392)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩) (by decide +kernel) c4_B0a_sub_139_p0 c4_B0a_sub_139_p1) c4_B0a_sub_139_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩) (by decide +kernel) c4_B0a_sub_139_p3 c4_B0a_sub_139_p4) c4_B0a_sub_139_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩) (by decide +kernel) c4_B0a_sub_139_p6 c4_B0a_sub_139_p7) c4_B0a_sub_139_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩) (by decide +kernel) c4_B0a_sub_139_p9 c4_B0a_sub_139_p10) c4_B0a_sub_139_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13386809 13386809) (.lf 15850225 15850225)) (.spT (.lf 13373963 13373963) (.lf 15837564 15837564))) (.spC (.spT (.lf 18313641 18313641) (.lf 19464595 19621978)) (.spT (.lf 18301166 18301166) (.lf 19455091 19612474)))) (.spT (.spC (.spT (.lf 13361158 13361158) (.lf 15824947 15824947)) (.spT (.lf 13348394 13348394) (.lf 15812374 15812374))) (.spC (.spT (.lf 18288737 18288737) (.lf 19445545 19602886)) (.spT (.lf 18276354 18276354) (.lf 19426564 19583906))))) (.spC (.spT (.lf 24466168 24466168) (.lf 29393185 29393185)) (.spT (.lf 24442251 24442251) (.lf 29370020 29370020)))) (.spT (.spC (.spT (.spC (.spT (.lf 13335672 13335672) (.lf 15799845 15799845)) (.spT (.lf 13322991 13322991) (.lf 15787359 15787359))) (.spC (.spT (.lf 18264017 18264017) (.lf 19417106 19574534)) (.spT (.lf 18251726 18251726) (.lf 19407630 19565057)))) (.spT (.spC (.spT (.lf 13310351 13310351) (.lf 15774916 15774916)) (.spT (.lf 13297752 13297752) (.lf 15762516 15762516))) (.spC (.spT (.lf 18239480 18239480) (.lf 19388622 19546007)) (.spT (.lf 18227279 18227279) (.lf 19379159 19536545))))) (.spC (.spT (.lf 24418540 24418540) (.lf 29347079 29347079)) (.spT (.lf 24395033 24395033) (.lf 29324361 29324361))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13285194 13285194) (.lf 15750159 15750159)) (.spT (.lf 13272676 13272676) (.lf 15737844 15737844))) (.spC (.spT (.lf 18215124 18215124) (.lf 19369747 19517745)) (.spT (.lf 18203013 18203013) (.lf 19360299 19517745)))) (.spT (.spC (.spT (.lf 13260198 13260198) (.lf 15725572 15725572)) (.spT (.lf 13247760 13247760) (.lf 15713343 15713343))) (.spC (.spT (.lf 18190947 18190947) (.lf 19341346 19498764)) (.spT (.lf 18178925 18178925) (.lf 19331907 19489325))))) (.spC (.spT (.lf 24371730 24371730) (.lf 29301863 29301863)) (.spT (.lf 24348627 24348627) (.lf 29279583 29279583)))) (.spT (.spC (.spT (.spC (.spT (.lf 13235362 13235362) (.lf 15701155 15701155)) (.spT (.lf 13223004 13223004) (.lf 15689009 15689009))) (.spC (.spT (.lf 18166948 18166948) (.lf 19319542 19467426)) (.spT (.lf 18155015 18155015) (.lf 19310118 19467426)))) (.spT (.spC (.spT (.lf 13210685 13210685) (.lf 15676905 15676905)) (.spT (.lf 13198406 13198406) (.lf 15664843 15664843))) (.spC (.spT (.lf 18143125 18143125) (.lf 19310118 19457974)) (.spT (.lf 18131279 18131279) (.lf 19281887 19439154))))) (.spC (.spT (.lf 24325723 24325723) (.lf 29257520 29257520)) (.spT (.lf 24303016 24303016) (.lf 29235672 29235672)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13186166 13186166) (.lf 15652821 15652821)) (.spT (.lf 13173965 13173965) (.lf 15640841 15640841))) (.spC (.spT (.lf 18119477 18119477) (.lf 19275826 19432606)) (.spT (.lf 18107717 18107717) (.lf 19266414 19423194)))) (.spT (.spC (.spT (.lf 13161803 13161803) (.lf 15628902 15628902)) (.spT (.lf 13149679 13149679) (.lf 15617004 15617004))) (.spC (.spT (.lf 18096001 18096001) (.lf 19257029 19408965)) (.spT (.lf 18084328 18084328) (.lf 19238233 19390169))))) (.spC (.spT (.lf 24280505 24280505) (.lf 29214036 29214036)) (.spT (.lf 24258188 24258188) (.lf 29192611 29192611)))) (.spT (.spC (.spT (.spC (.spT (.lf 13137594 13137594) (.lf 15605146 15605146)) (.spT (.lf 13125548 13125548) (.lf 15593329 15593329))) (.spC (.spT (.lf 18072698 18072698) (.lf 19228835 19379068)) (.spT (.lf 18061110 18061110) (.lf 19219446 19369679)))) (.spT (.spC (.spT (.lf 13113539 13113539) (.lf 15581552 15581552)) (.spT (.lf 13101569 13101569) (.lf 15569815 15569815))) (.spC (.spT (.lf 18049564 18049564) (.lf 19205235 19355465)) (.spT (.lf 18038061 18038061) (.lf 19195849 19346078))))) (.spC (.spT (.lf 24236064 24236064) (.lf 29171396 29171396)) (.spT (.lf 24214129 24214129) (.lf 29150387 29150387))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13089636 13089636) (.lf 15558117 15558117)) (.spT (.lf 13077741 13077741) (.lf 15546460 15546460))) (.spC (.spT (.lf 18026599 18026599) (.lf 19181880 19332155)) (.spT (.lf 18015179 18015179) (.lf 19172518 19322793)))) (.spT (.spC (.spT (.lf 13065883 13065883) (.lf 15534842 15534842)) (.spT (.lf 13054063 13054063) (.lf 15523264 15523264))) (.spC (.spT (.lf 18003801 18003801) (.lf 19158311 19308581)) (.spT (.lf 17992464 17992464) (.lf 19148952 19299222))))) (.spC (.spT (.lf 24192384 24192384) (.lf 29129584 29129584)) (.spT (.lf 24170826 24170826) (.lf 29108985 29108985)))) (.spT (.spC (.spT (.spC (.spT (.lf 13042280 13042280) (.lf 15511724 15511724)) (.spT (.lf 13030534 13030534) (.lf 15500224 15500224))) (.spC (.spT (.lf 17981169 17981169) (.lf 19135109 19293725)) (.spT (.lf 17969915 17969915) (.lf 19125774 19275056)))) (.spT (.spC (.spT (.lf 13018825 13018825) (.lf 15488763 15488763)) (.spT (.lf 13007152 13007152) (.lf 15477340 15477340))) (.spC (.spT (.lf 17958701 17958701) (.lf 19120947 19272573)) (.spT (.lf 17947528 17947528) (.lf 19102265 19253891))))) (.spC (.spT (.lf 24149454 24149454) (.lf 29088589 29088589)) (.spT (.lf 24128266 24128266) (.lf 29068392 29068392)))))) = true) :=
  ⟨c4_B0a_sub_138, c4_B0a_sub_139⟩
