-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:28:35.027514+00:00
-- url     : https://prove2.me/submissions/971169cd-7457-4f43-9356-3a8c815200ab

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_7_p0 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49311095 66800483) (.lf 56608252 76751152)) (.lf 56442892 76530672)) (.spC (.lf 55840104 75489493) (.lf 55840104 75489493))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_7_p1 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 55350737 74620144) (.lf 55350737 74620144)) (.spC (.lf 54919992 73920183) (.lf 54919992 73920183))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_7_p2 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 54500365 73236240) (.lf 54500365 73236240)) (.spC (.lf 54181649 72651928) (.lf 54181649 72651928))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_7_p3 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 53919450 72126294) (.lf 53919450 72126294)) (.spC (.lf 53709238 71705869) (.spT (.lf 53907549 53907549) (.lf 53604337 71548518)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_7_p4 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53750912 53750912) (.lf 53509108 71358821)) (.spT (.lf 53603331 53603331) (.lf 53430802 71202209))) (.spC (.spT (.lf 53464214 53464214) (.lf 53326623 70993851)) (.spT (.lf 53333020 53333020) (.lf 53248546 70837696)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_7_p5 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53209252 53209252) (.lf 53170240 70681186)) (.spT (.lf 53092450 53092450) (.lf 53092391 70525490))) (.spC (.spT (.lf 52982192 52982192) (.lf 53040682 70396160)) (.spT (.lf 52878090 52878090) (.lf 52963024 70240844)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_7_p6 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52779781 52779781) (.lf 52912132 70112465)) (.spT (.lf 52686934 52686934) (.lf 52886308 70009171))) (.spC (.spT (.lf 52599238 52599238) (.lf 52834661 69880155)) (.spT (.lf 52516406 52516406) (.lf 52783115 69777063)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_7_p7 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52438171 52438171) (.lf 52731682 69674297)) (.spT (.lf 52364285 52364285) (.lf 52680212 69571356))) (.spC (.spT (.lf 52294516 52294516) (.lf 52654502 69494188)) (.spT (.lf 52228649 52228649) (.lf 52628791 69391347)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_7 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 49311095 66800483) (.lf 56608252 76751152)) (.lf 56442892 76530672)) (.spC (.lf 55840104 75489493) (.lf 55840104 75489493))) (.spC (.spC (.lf 55350737 74620144) (.lf 55350737 74620144)) (.spC (.lf 54919992 73920183) (.lf 54919992 73920183)))) (.spC (.spC (.spC (.lf 54500365 73236240) (.lf 54500365 73236240)) (.spC (.lf 54181649 72651928) (.lf 54181649 72651928))) (.spC (.spC (.lf 53919450 72126294) (.lf 53919450 72126294)) (.spC (.lf 53709238 71705869) (.spT (.lf 53907549 53907549) (.lf 53604337 71548518)))))) (.spC (.spC (.spC (.spC (.spT (.lf 53750912 53750912) (.lf 53509108 71358821)) (.spT (.lf 53603331 53603331) (.lf 53430802 71202209))) (.spC (.spT (.lf 53464214 53464214) (.lf 53326623 70993851)) (.spT (.lf 53333020 53333020) (.lf 53248546 70837696)))) (.spC (.spC (.spT (.lf 53209252 53209252) (.lf 53170240 70681186)) (.spT (.lf 53092450 53092450) (.lf 53092391 70525490))) (.spC (.spT (.lf 52982192 52982192) (.lf 53040682 70396160)) (.spT (.lf 52878090 52878090) (.lf 52963024 70240844))))) (.spC (.spC (.spC (.spT (.lf 52779781 52779781) (.lf 52912132 70112465)) (.spT (.lf 52686934 52686934) (.lf 52886308 70009171))) (.spC (.spT (.lf 52599238 52599238) (.lf 52834661 69880155)) (.spT (.lf 52516406 52516406) (.lf 52783115 69777063)))) (.spC (.spC (.spT (.lf 52438171 52438171) (.lf 52731682 69674297)) (.spT (.lf 52364285 52364285) (.lf 52680212 69571356))) (.spC (.spT (.lf 52294516 52294516) (.lf 52654502 69494188)) (.spT (.lf 52228649 52228649) (.lf 52628791 69391347))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B3_sub_7_p0 c4_B3_sub_7_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) c4_B3_sub_7_p2 c4_B3_sub_7_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) c4_B3_sub_7_p4 c4_B3_sub_7_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) c4_B3_sub_7_p6 c4_B3_sub_7_p7)))

private theorem c4_B3_sub_8_p0 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 85494053 117132347) (.lf 99938253 137432305)) (.spT (.lf 100292919 100292919) (.lf 99548631 136360842))) (.spC (.spT (.lf 99660477 99660477) (.lf 99063876 135487981)) (.spT (.lf 99127541 99127541) (.lf 98773933 134714800)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_8_p1 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 98677725 98677725) (.lf 98485674 134041254)) (.spT (.lf 98297953 98297953) (.lf 98293506 133560836))) (.spC (.spT (.lf 97977671 97977671) (.lf 98149802 133081729)) (.spT (.lf 97708271 97708271) (.lf 98006098 132698518)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_8_p2 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 97482666 97482666) (.lf 97914956 132323862)) (.spT (.lf 97294975 97294975) (.lf 97914956 132037002))) (.spC (.spT (.lf 97140278 97140278) (.lf 97867192 131750561)) (.spT (.lf 97014428 97014428) (.lf 97867192 131559414)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_8_p3 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 96913913 96913913) (.lf 97867146 131368594)) (.spT (.lf 96835734 96835734) (.lf 97914956 131225164))) (.spC (.spT (.lf 96777322 96777322) (.lf 97962719 131129591)) (.spT (.lf 96736460 96736460) (.lf 98010576 130986020)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_8 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 85494053 117132347) (.lf 99938253 137432305)) (.spT (.lf 100292919 100292919) (.lf 99548631 136360842))) (.spC (.spT (.lf 99660477 99660477) (.lf 99063876 135487981)) (.spT (.lf 99127541 99127541) (.lf 98773933 134714800)))) (.spC (.spC (.spT (.lf 98677725 98677725) (.lf 98485674 134041254)) (.spT (.lf 98297953 98297953) (.lf 98293506 133560836))) (.spC (.spT (.lf 97977671 97977671) (.lf 98149802 133081729)) (.spT (.lf 97708271 97708271) (.lf 98006098 132698518))))) (.spC (.spC (.spC (.spT (.lf 97482666 97482666) (.lf 97914956 132323862)) (.spT (.lf 97294975 97294975) (.lf 97914956 132037002))) (.spC (.spT (.lf 97140278 97140278) (.lf 97867192 131750561)) (.spT (.lf 97014428 97014428) (.lf 97867192 131559414)))) (.spC (.spC (.spT (.lf 96913913 96913913) (.lf 97867146 131368594)) (.spT (.lf 96835734 96835734) (.lf 97914956 131225164))) (.spC (.spT (.lf 96777322 96777322) (.lf 97962719 131129591)) (.spT (.lf 96736460 96736460) (.lf 98010576 130986020)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B3_sub_8_p0 c4_B3_sub_8_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B3_sub_8_p2 c4_B3_sub_8_p3))

private theorem c4_B3_sub_9_p0 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 157223879 219630091) (.lf 157223879 219630091)) (.lf 185480705 261653063)) (.spT (.lf 186146383 186146383) (.lf 184938364 259664478))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_9_p1 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 185513125 185513125) (.lf 184938364 258401485)) (.spT (.lf 185189428 185189428) (.lf 185119144 257678363))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_9_p2 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 185087729 185087729) (.lf 185476822 257133365)) (.spT (.lf 185148884 185148884) (.lf 185930089 256861405))) (.spC (.spT (.lf 185331684 185331684) (.lf 186476676 256861227)) (.spT (.lf 185606671 185606671) (.lf 187114982 256952414)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_9 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 157223879 219630091) (.lf 157223879 219630091)) (.lf 185480705 261653063)) (.spT (.lf 186146383 186146383) (.lf 184938364 259664478))) (.spC (.spT (.lf 185513125 185513125) (.lf 184938364 258401485)) (.spT (.lf 185189428 185189428) (.lf 185119144 257678363)))) (.spC (.spC (.spT (.lf 185087729 185087729) (.lf 185476822 257133365)) (.spT (.lf 185148884 185148884) (.lf 185930089 256861405))) (.spC (.spT (.lf 185331684 185331684) (.lf 186476676 256861227)) (.spT (.lf 185606671 185606671) (.lf 187114982 256952414))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B3_sub_9_p0 c4_B3_sub_9_p1) c4_B3_sub_9_p2)

private theorem c4_B3_sub_10_p0 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 296655226 433080714) (.lf 296655226 433080714)) (.lf 351591379 522351963)) (.spT (.lf 297816303 429979133) (.lf 352967470 519599780))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_10_p1 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 300142735 429964009) (.lf 355724723 519242577)) (.spT (.lf 302092741 430224124) (.lf 358866550 519940761))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_10 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 296655226 433080714) (.lf 296655226 433080714)) (.lf 351591379 522351963)) (.spT (.lf 297816303 429979133) (.lf 352967470 519599780))) (.spC (.spT (.lf 300142735 429964009) (.lf 355724723 519242577)) (.spT (.lf 302092741 430224124) (.lf 358866550 519940761)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B3_sub_10_p0 c4_B3_sub_10_p1)

theorem c4_B3_sub_11 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 562867723 893907595) (.lf 562867723 893907595)) (.lf 667102487 1097165384)) (.spT (.lf 573404163 895412068) (.lf 679590119 1097165384))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_12 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1057908956 1976238032) (.lf 1057908956 1976238032)) (.lf 1242315105 2461517370)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B3_sub_14_p0 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 16694418 21774602) (.lf 20497703 26778924)) (.spT (.lf 16524778 21514767) (.lf 20338188 26559591))) (.spC (.spT (.lf 16352948 21291918) (.lf 20199540 26341803)) (.spT (.lf 16190365 21061416) (.lf 20022867 26106240)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_14_p1 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 16002868 20862569) (.lf 19887059 25912017)) (.spT (.lf 15878211 20669532) (.lf 19732145 25679647))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_14_p2 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 15770102 20434949) (.lf 19597796 25487506)) (.spT (.spC (.lf 15655048 20271639) (.lf 15655048 20271639)) (.lf 19454816 25287334))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_14_p3 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 15482808 20053894) (.lf 15482808 20053894)) (.lf 19334629 25114129)) (.spT (.spC (.lf 15287381 19848916) (.lf 15287381 19848916)) (.lf 19184165 24907241))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_14_p4 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 15190877 19675947) (.lf 15190877 19675947)) (.lf 19063061 24739573)) (.spT (.spC (.lf 15079994 19527379) (.spT (.lf 15046584 15046584) (.lf 15021088 19453747))) (.lf 18923914 24554044))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_14_p5 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 14852449 19251181) (.spT (.lf 14895800 14895800) (.lf 14895962 19280190))) (.lf 18822906 24398070)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_14_p6 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14821892 14821892) (.lf 14830555 19196185)) (.spT (.lf 14748947 14748947) (.lf 14765699 19109709))) (.lf 18703832 24224038)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_14_p7 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14676947 14676947) (.lf 14715295 19022656)) (.spT (.lf 14605873 14605873) (.lf 14650817 18943849))) (.lf 18594610 24078462)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_14_p8 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14535708 14535708) (.lf 14600862 18879072)) (.spT (.lf 14466434 14466434) (.lf 14529708 18779456))) (.lf 18467993 23915669)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_14 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 16694418 21774602) (.lf 20497703 26778924)) (.spT (.lf 16524778 21514767) (.lf 20338188 26559591))) (.spC (.spT (.lf 16352948 21291918) (.lf 20199540 26341803)) (.spT (.lf 16190365 21061416) (.lf 20022867 26106240)))) (.spC (.spC (.spT (.lf 16002868 20862569) (.lf 19887059 25912017)) (.spT (.lf 15878211 20669532) (.lf 19732145 25679647))) (.spC (.spT (.lf 15770102 20434949) (.lf 19597796 25487506)) (.spT (.spC (.lf 15655048 20271639) (.lf 15655048 20271639)) (.lf 19454816 25287334))))) (.spC (.spC (.spC (.spT (.spC (.lf 15482808 20053894) (.lf 15482808 20053894)) (.lf 19334629 25114129)) (.spT (.spC (.lf 15287381 19848916) (.lf 15287381 19848916)) (.lf 19184165 24907241))) (.spC (.spT (.spC (.lf 15190877 19675947) (.lf 15190877 19675947)) (.lf 19063061 24739573)) (.spT (.spC (.lf 15079994 19527379) (.spT (.lf 15046584 15046584) (.lf 15021088 19453747))) (.lf 18923914 24554044)))) (.spC (.spC (.spT (.spC (.lf 14852449 19251181) (.spT (.lf 14895800 14895800) (.lf 14895962 19280190))) (.lf 18822906 24398070)) (.spT (.spC (.spT (.lf 14821892 14821892) (.lf 14830555 19196185)) (.spT (.lf 14748947 14748947) (.lf 14765699 19109709))) (.lf 18703832 24224038))) (.spC (.spT (.spC (.spT (.lf 14676947 14676947) (.lf 14715295 19022656)) (.spT (.lf 14605873 14605873) (.lf 14650817 18943849))) (.lf 18594610 24078462)) (.spT (.spC (.spT (.lf 14535708 14535708) (.lf 14600862 18879072)) (.spT (.lf 14466434 14466434) (.lf 14529708 18779456))) (.lf 18467993 23915669)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B3_sub_14_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩) (by decide +kernel) c4_B3_sub_14_p1 c4_B3_sub_14_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩) (by decide +kernel) c4_B3_sub_14_p3 c4_B3_sub_14_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩) (by decide +kernel) c4_B3_sub_14_p5 c4_B3_sub_14_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩) (by decide +kernel) c4_B3_sub_14_p7 c4_B3_sub_14_p8))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 49311095 66800483) (.lf 56608252 76751152)) (.lf 56442892 76530672)) (.spC (.lf 55840104 75489493) (.lf 55840104 75489493))) (.spC (.spC (.lf 55350737 74620144) (.lf 55350737 74620144)) (.spC (.lf 54919992 73920183) (.lf 54919992 73920183)))) (.spC (.spC (.spC (.lf 54500365 73236240) (.lf 54500365 73236240)) (.spC (.lf 54181649 72651928) (.lf 54181649 72651928))) (.spC (.spC (.lf 53919450 72126294) (.lf 53919450 72126294)) (.spC (.lf 53709238 71705869) (.spT (.lf 53907549 53907549) (.lf 53604337 71548518)))))) (.spC (.spC (.spC (.spC (.spT (.lf 53750912 53750912) (.lf 53509108 71358821)) (.spT (.lf 53603331 53603331) (.lf 53430802 71202209))) (.spC (.spT (.lf 53464214 53464214) (.lf 53326623 70993851)) (.spT (.lf 53333020 53333020) (.lf 53248546 70837696)))) (.spC (.spC (.spT (.lf 53209252 53209252) (.lf 53170240 70681186)) (.spT (.lf 53092450 53092450) (.lf 53092391 70525490))) (.spC (.spT (.lf 52982192 52982192) (.lf 53040682 70396160)) (.spT (.lf 52878090 52878090) (.lf 52963024 70240844))))) (.spC (.spC (.spC (.spT (.lf 52779781 52779781) (.lf 52912132 70112465)) (.spT (.lf 52686934 52686934) (.lf 52886308 70009171))) (.spC (.spT (.lf 52599238 52599238) (.lf 52834661 69880155)) (.spT (.lf 52516406 52516406) (.lf 52783115 69777063)))) (.spC (.spC (.spT (.lf 52438171 52438171) (.lf 52731682 69674297)) (.spT (.lf 52364285 52364285) (.lf 52680212 69571356))) (.spC (.spT (.lf 52294516 52294516) (.lf 52654502 69494188)) (.spT (.lf 52228649 52228649) (.lf 52628791 69391347))))))) = true) ∧
    (evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 85494053 117132347) (.lf 99938253 137432305)) (.spT (.lf 100292919 100292919) (.lf 99548631 136360842))) (.spC (.spT (.lf 99660477 99660477) (.lf 99063876 135487981)) (.spT (.lf 99127541 99127541) (.lf 98773933 134714800)))) (.spC (.spC (.spT (.lf 98677725 98677725) (.lf 98485674 134041254)) (.spT (.lf 98297953 98297953) (.lf 98293506 133560836))) (.spC (.spT (.lf 97977671 97977671) (.lf 98149802 133081729)) (.spT (.lf 97708271 97708271) (.lf 98006098 132698518))))) (.spC (.spC (.spC (.spT (.lf 97482666 97482666) (.lf 97914956 132323862)) (.spT (.lf 97294975 97294975) (.lf 97914956 132037002))) (.spC (.spT (.lf 97140278 97140278) (.lf 97867192 131750561)) (.spT (.lf 97014428 97014428) (.lf 97867192 131559414)))) (.spC (.spC (.spT (.lf 96913913 96913913) (.lf 97867146 131368594)) (.spT (.lf 96835734 96835734) (.lf 97914956 131225164))) (.spC (.spT (.lf 96777322 96777322) (.lf 97962719 131129591)) (.spT (.lf 96736460 96736460) (.lf 98010576 130986020)))))) = true) ∧
    (evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 157223879 219630091) (.lf 157223879 219630091)) (.lf 185480705 261653063)) (.spT (.lf 186146383 186146383) (.lf 184938364 259664478))) (.spC (.spT (.lf 185513125 185513125) (.lf 184938364 258401485)) (.spT (.lf 185189428 185189428) (.lf 185119144 257678363)))) (.spC (.spC (.spT (.lf 185087729 185087729) (.lf 185476822 257133365)) (.spT (.lf 185148884 185148884) (.lf 185930089 256861405))) (.spC (.spT (.lf 185331684 185331684) (.lf 186476676 256861227)) (.spT (.lf 185606671 185606671) (.lf 187114982 256952414))))) = true) ∧
    (evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 296655226 433080714) (.lf 296655226 433080714)) (.lf 351591379 522351963)) (.spT (.lf 297816303 429979133) (.lf 352967470 519599780))) (.spC (.spT (.lf 300142735 429964009) (.lf 355724723 519242577)) (.spT (.lf 302092741 430224124) (.lf 358866550 519940761)))) = true) ∧
    (evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 562867723 893907595) (.lf 562867723 893907595)) (.lf 667102487 1097165384)) (.spT (.lf 573404163 895412068) (.lf 679590119 1097165384))) = true) ∧
    (evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1057908956 1976238032) (.lf 1057908956 1976238032)) (.lf 1242315105 2461517370)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 16694418 21774602) (.lf 20497703 26778924)) (.spT (.lf 16524778 21514767) (.lf 20338188 26559591))) (.spC (.spT (.lf 16352948 21291918) (.lf 20199540 26341803)) (.spT (.lf 16190365 21061416) (.lf 20022867 26106240)))) (.spC (.spC (.spT (.lf 16002868 20862569) (.lf 19887059 25912017)) (.spT (.lf 15878211 20669532) (.lf 19732145 25679647))) (.spC (.spT (.lf 15770102 20434949) (.lf 19597796 25487506)) (.spT (.spC (.lf 15655048 20271639) (.lf 15655048 20271639)) (.lf 19454816 25287334))))) (.spC (.spC (.spC (.spT (.spC (.lf 15482808 20053894) (.lf 15482808 20053894)) (.lf 19334629 25114129)) (.spT (.spC (.lf 15287381 19848916) (.lf 15287381 19848916)) (.lf 19184165 24907241))) (.spC (.spT (.spC (.lf 15190877 19675947) (.lf 15190877 19675947)) (.lf 19063061 24739573)) (.spT (.spC (.lf 15079994 19527379) (.spT (.lf 15046584 15046584) (.lf 15021088 19453747))) (.lf 18923914 24554044)))) (.spC (.spC (.spT (.spC (.lf 14852449 19251181) (.spT (.lf 14895800 14895800) (.lf 14895962 19280190))) (.lf 18822906 24398070)) (.spT (.spC (.spT (.lf 14821892 14821892) (.lf 14830555 19196185)) (.spT (.lf 14748947 14748947) (.lf 14765699 19109709))) (.lf 18703832 24224038))) (.spC (.spT (.spC (.spT (.lf 14676947 14676947) (.lf 14715295 19022656)) (.spT (.lf 14605873 14605873) (.lf 14650817 18943849))) (.lf 18594610 24078462)) (.spT (.spC (.spT (.lf 14535708 14535708) (.lf 14600862 18879072)) (.spT (.lf 14466434 14466434) (.lf 14529708 18779456))) (.lf 18467993 23915669)))))) = true) :=
  ⟨c4_B3_sub_7, c4_B3_sub_8, c4_B3_sub_9, c4_B3_sub_10, c4_B3_sub_11, c4_B3_sub_12, c4_B3_bot_s0_2, c4_B3_sub_14⟩
