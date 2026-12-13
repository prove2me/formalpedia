-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P01_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:05.886462+00:00
-- url     : https://prove2.me/submissions/0060b58e-3890-4b34-a300-fa46299591f9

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_43_p0 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58469325 81160934) (.lf 67576285 93831487)) (.spT (.lf 58394310 80983579) (.lf 67642277 93666506))) (.spC (.spT (.lf 58394310 80554177) (.lf 67642277 93501331)) (.spT (.lf 58451391 80409278) (.lf 67708399 93369088)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_43_p1 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58508250 80297811) (.lf 67774262 93270229)) (.spT (.lf 58594039 80179415) (.lf 67873638 93170853))) (.spC (.spT (.lf 58651288 80067216) (.lf 67939953 93071348)) (.spT (.lf 58471465 79981778) (.lf 68039523 93004968)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_43_p2 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58557124 79928531) (.lf 68139198 92970800)) (.spT (.lf 58642942 79842842) (.lf 68239060 92904225))) (.spC (.spT (.lf 58728957 79790267) (.lf 68339150 92870807)) (.spT (.lf 58843774 79764694) (.lf 68472756 92870807)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_43_p3 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58929790 79711987) (.lf 68572847 92837259)) (.spT (.lf 59045000 79686327) (.lf 68706909 92837259))) (.spC (.spT (.lf 58891524 79425287) (.lf 68841234 92870840)) (.spT (.lf 59006659 79399000) (.lf 68975820 92870840)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_43_p4 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59116738 79400370) (.lf 69104497 92897342)) (.spT (.lf 59232313 79407758) (.lf 69239599 92931117))) (.spC (.spT (.lf 59377037 79408624) (.lf 69408773 92965025)) (.spT (.lf 59221463 79416045) (.lf 69544470 92998949)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_43_p5 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59365583 79416418) (.lf 69713712 93032377)) (.spT (.lf 59481645 79457944) (.lf 69850005 93100524))) (.spC (.spT (.lf 59598090 79499533) (.lf 69986748 93168820)) (.spT (.lf 59743807 79534559) (.lf 70157865 93237267)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_43_p6 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59890676 79534672) (.lf 70330336 93271066)) (.spT (.lf 60007765 79576566) (.lf 70467834 93339815))) (.spC (.spT (.lf 60154469 79646244) (.lf 70640110 93443140)) (.spT (.lf 60301402 79681562) (.lf 70812656 93512159)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_43_p7 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60419240 79723826) (.lf 70951034 93581449)) (.spT (.lf 60566892 79793994) (.lf 71124423 93685483))) (.spC (.spT (.lf 60715122 79829590) (.lf 71298492 93755077)) (.spT (.lf 60833822 79906908) (.lf 71437883 93859620)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_43 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 58469325 81160934) (.lf 67576285 93831487)) (.spT (.lf 58394310 80983579) (.lf 67642277 93666506))) (.spC (.spT (.lf 58394310 80554177) (.lf 67642277 93501331)) (.spT (.lf 58451391 80409278) (.lf 67708399 93369088)))) (.spC (.spC (.spT (.lf 58508250 80297811) (.lf 67774262 93270229)) (.spT (.lf 58594039 80179415) (.lf 67873638 93170853))) (.spC (.spT (.lf 58651288 80067216) (.lf 67939953 93071348)) (.spT (.lf 58471465 79981778) (.lf 68039523 93004968))))) (.spC (.spC (.spC (.spT (.lf 58557124 79928531) (.lf 68139198 92970800)) (.spT (.lf 58642942 79842842) (.lf 68239060 92904225))) (.spC (.spT (.lf 58728957 79790267) (.lf 68339150 92870807)) (.spT (.lf 58843774 79764694) (.lf 68472756 92870807)))) (.spC (.spC (.spT (.lf 58929790 79711987) (.lf 68572847 92837259)) (.spT (.lf 59045000 79686327) (.lf 68706909 92837259))) (.spC (.spT (.lf 58891524 79425287) (.lf 68841234 92870840)) (.spT (.lf 59006659 79399000) (.lf 68975820 92870840)))))) (.spC (.spC (.spC (.spC (.spT (.lf 59116738 79400370) (.lf 69104497 92897342)) (.spT (.lf 59232313 79407758) (.lf 69239599 92931117))) (.spC (.spT (.lf 59377037 79408624) (.lf 69408773 92965025)) (.spT (.lf 59221463 79416045) (.lf 69544470 92998949)))) (.spC (.spC (.spT (.lf 59365583 79416418) (.lf 69713712 93032377)) (.spT (.lf 59481645 79457944) (.lf 69850005 93100524))) (.spC (.spT (.lf 59598090 79499533) (.lf 69986748 93168820)) (.spT (.lf 59743807 79534559) (.lf 70157865 93237267))))) (.spC (.spC (.spC (.spT (.lf 59890676 79534672) (.lf 70330336 93271066)) (.spT (.lf 60007765 79576566) (.lf 70467834 93339815))) (.spC (.spT (.lf 60154469 79646244) (.lf 70640110 93443140)) (.spT (.lf 60301402 79681562) (.lf 70812656 93512159)))) (.spC (.spC (.spT (.lf 60419240 79723826) (.lf 70951034 93581449)) (.spT (.lf 60566892 79793994) (.lf 71124423 93685483))) (.spC (.spT (.lf 60715122 79829590) (.lf 71298492 93755077)) (.spT (.lf 60833822 79906908) (.lf 71437883 93859620))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B5_sub_43_p0 c4_B5_sub_43_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B5_sub_43_p2 c4_B5_sub_43_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B5_sub_43_p4 c4_B5_sub_43_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B5_sub_43_p6 c4_B5_sub_43_p7)))

private theorem c4_B5_sub_44_p0 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 103871147 144819549) (.lf 121977127 170549099)) (.spT (.lf 104481556 144907283) (.lf 122693937 170788036))) (.spC (.spT (.lf 105197596 145090315) (.lf 123534792 171148435)) (.spT (.lf 105815799 145300164) (.lf 124260755 171511417)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_44_p1 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 106052527 145545781) (.lf 125112658 171936732)) (.spT (.lf 106728021 145806783) (.lf 125909554 172365830))) (.spC (.spT (.lf 107460996 146118761) (.lf 126774263 172860207)) (.spT (.lf 108145461 146445344) (.lf 127581742 173357118)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_44_p2 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 108882113 146756161) (.lf 128450788 173851249)) (.spT (.lf 109628612 147199440) (.lf 129331450 174480293))) (.spC (.spT (.lf 110272872 147545817) (.lf 130091498 174986992)) (.spT (.lf 110773818 147995198) (.lf 130984283 175624696)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_44_p3 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 111279654 148445965) (.lf 131886997 176265878)) (.spT (.lf 111988094 148850139) (.lf 132726630 176847163))) (.spC (.spT (.lf 112700710 149257584) (.lf 133571212 177432762)) (.spT (.lf 113473389 149718534) (.lf 134486980 178086881)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_44 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 103871147 144819549) (.lf 121977127 170549099)) (.spT (.lf 104481556 144907283) (.lf 122693937 170788036))) (.spC (.spT (.lf 105197596 145090315) (.lf 123534792 171148435)) (.spT (.lf 105815799 145300164) (.lf 124260755 171511417)))) (.spC (.spC (.spT (.lf 106052527 145545781) (.lf 125112658 171936732)) (.spT (.lf 106728021 145806783) (.lf 125909554 172365830))) (.spC (.spT (.lf 107460996 146118761) (.lf 126774263 172860207)) (.spT (.lf 108145461 146445344) (.lf 127581742 173357118))))) (.spC (.spC (.spC (.spT (.lf 108882113 146756161) (.lf 128450788 173851249)) (.spT (.lf 109628612 147199440) (.lf 129331450 174480293))) (.spC (.spT (.lf 110272872 147545817) (.lf 130091498 174986992)) (.spT (.lf 110773818 147995198) (.lf 130984283 175624696)))) (.spC (.spC (.spT (.lf 111279654 148445965) (.lf 131886997 176265878)) (.spT (.lf 111988094 148850139) (.lf 132726630 176847163))) (.spC (.spT (.lf 112700710 149257584) (.lf 133571212 177432762)) (.spT (.lf 113473389 149718534) (.lf 134486980 178086881)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B5_sub_44_p0 c4_B5_sub_44_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B5_sub_44_p2 c4_B5_sub_44_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 58469325 81160934) (.lf 67576285 93831487)) (.spT (.lf 58394310 80983579) (.lf 67642277 93666506))) (.spC (.spT (.lf 58394310 80554177) (.lf 67642277 93501331)) (.spT (.lf 58451391 80409278) (.lf 67708399 93369088)))) (.spC (.spC (.spT (.lf 58508250 80297811) (.lf 67774262 93270229)) (.spT (.lf 58594039 80179415) (.lf 67873638 93170853))) (.spC (.spT (.lf 58651288 80067216) (.lf 67939953 93071348)) (.spT (.lf 58471465 79981778) (.lf 68039523 93004968))))) (.spC (.spC (.spC (.spT (.lf 58557124 79928531) (.lf 68139198 92970800)) (.spT (.lf 58642942 79842842) (.lf 68239060 92904225))) (.spC (.spT (.lf 58728957 79790267) (.lf 68339150 92870807)) (.spT (.lf 58843774 79764694) (.lf 68472756 92870807)))) (.spC (.spC (.spT (.lf 58929790 79711987) (.lf 68572847 92837259)) (.spT (.lf 59045000 79686327) (.lf 68706909 92837259))) (.spC (.spT (.lf 58891524 79425287) (.lf 68841234 92870840)) (.spT (.lf 59006659 79399000) (.lf 68975820 92870840)))))) (.spC (.spC (.spC (.spC (.spT (.lf 59116738 79400370) (.lf 69104497 92897342)) (.spT (.lf 59232313 79407758) (.lf 69239599 92931117))) (.spC (.spT (.lf 59377037 79408624) (.lf 69408773 92965025)) (.spT (.lf 59221463 79416045) (.lf 69544470 92998949)))) (.spC (.spC (.spT (.lf 59365583 79416418) (.lf 69713712 93032377)) (.spT (.lf 59481645 79457944) (.lf 69850005 93100524))) (.spC (.spT (.lf 59598090 79499533) (.lf 69986748 93168820)) (.spT (.lf 59743807 79534559) (.lf 70157865 93237267))))) (.spC (.spC (.spC (.spT (.lf 59890676 79534672) (.lf 70330336 93271066)) (.spT (.lf 60007765 79576566) (.lf 70467834 93339815))) (.spC (.spT (.lf 60154469 79646244) (.lf 70640110 93443140)) (.spT (.lf 60301402 79681562) (.lf 70812656 93512159)))) (.spC (.spC (.spT (.lf 60419240 79723826) (.lf 70951034 93581449)) (.spT (.lf 60566892 79793994) (.lf 71124423 93685483))) (.spC (.spT (.lf 60715122 79829590) (.lf 71298492 93755077)) (.spT (.lf 60833822 79906908) (.lf 71437883 93859620))))))) = true) ∧
    (evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 103871147 144819549) (.lf 121977127 170549099)) (.spT (.lf 104481556 144907283) (.lf 122693937 170788036))) (.spC (.spT (.lf 105197596 145090315) (.lf 123534792 171148435)) (.spT (.lf 105815799 145300164) (.lf 124260755 171511417)))) (.spC (.spC (.spT (.lf 106052527 145545781) (.lf 125112658 171936732)) (.spT (.lf 106728021 145806783) (.lf 125909554 172365830))) (.spC (.spT (.lf 107460996 146118761) (.lf 126774263 172860207)) (.spT (.lf 108145461 146445344) (.lf 127581742 173357118))))) (.spC (.spC (.spC (.spT (.lf 108882113 146756161) (.lf 128450788 173851249)) (.spT (.lf 109628612 147199440) (.lf 129331450 174480293))) (.spC (.spT (.lf 110272872 147545817) (.lf 130091498 174986992)) (.spT (.lf 110773818 147995198) (.lf 130984283 175624696)))) (.spC (.spC (.spT (.lf 111279654 148445965) (.lf 131886997 176265878)) (.spT (.lf 111988094 148850139) (.lf 132726630 176847163))) (.spC (.spT (.lf 112700710 149257584) (.lf 133571212 177432762)) (.spT (.lf 113473389 149718534) (.lf 134486980 178086881)))))) = true) :=
  ⟨c4_B5_sub_43, c4_B5_sub_44⟩
