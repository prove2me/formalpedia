-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:46.978935+00:00
-- url     : https://prove2.me/submissions/6ffd0888-ce6d-476b-98f4-3e1468f24d29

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

private theorem c4_B2b_sub_61_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 17647773 17647773) (.lf 19068318 21831164)) (.spT (.lf 17599559 17599559) (.lf 19021923 21784769))) (.lf 29841968 34217586)) (.spT (.spT (.lf 17527918 17527918) (.lf 18910756 21655013)) (.lf 29744054 34151317))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17433642 17433642) (.lf 18855371 21601094)) (.spT (.lf 17340762 17340762) (.lf 18754491 21491044))) (.lf 29541544 33919272)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17249247 17249247) (.lf 18662865 21396468)) (.spT (.lf 17159068 17159068) (.lf 18562771 21287275))) (.lf 29311217 33682301)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17070194 17070194) (.lf 18481672 21199715)) (.spT (.lf 15725697 18075695) (.lf 18382550 21091582))) (.lf 29026643 33366268)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15648450 17994561) (.lf 18292252 20995634)) (.spT (.lf 15556939 17896225) (.lf 18185280 20879747))) (.lf 28879450 33201269)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15495110 17831737) (.lf 18113005 20803402)) (.spT (.lf 15396992 17718214) (.lf 17998310 20671061))) (.lf 28654707 32970085)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15302141 17591671) (.lf 17928367 20603076)) (.spT (.lf 15242426 17533459) (.lf 17858402 20533112))) (.lf 28404116 32689596)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15165393 17446420) (.lf 17768149 20430914)) (.spT (.lf 15071815 17319760) (.lf 17699012 20361777))) (.lf 28210609 32580385)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p8 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15007658 17253328) (.lf 17623671 20282396)) (.spT (.lf 14949262 17196540) (.lf 17555097 20213822))) (.lf 27981220 32333077)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p9 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14883567 17127796) (.lf 17477950 20131819)) (.spT (.lf 14811141 17048858) (.lf 17392900 20038263))) (.lf 27763362 32008760)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p10 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14732126 16958924) (.lf 17300111 19932380)) (.spT (.lf 14674635 16903015) (.lf 17232599 19864868))) (.lf 27635626 31863952)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p11 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14596130 16814998) (.lf 17140409 19761006)) (.spT (.lf 14553284 16773331) (.lf 17090095 19710692))) (.lf 27373710 31597043)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p12 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14482148 16696788) (.lf 17006559 19619791)) (.spT (.lf 14359459 16575655) (.lf 16940192 19553423))) (.spC (.lf 27252942 31521392) (.lf 27252942 31521392))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p13 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14314391 16532864) (.lf 16887023 19501286)) (.spT (.lf 14258747 16478759) (.lf 16821379 19435642))) (.lf 27007984 31185655)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p14 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14209884 16426346) (.lf 16763734 19373096)) (.spT (.lf 14120123 16322775) (.lf 16657840 19250911))) (.spC (.lf 26895917 31057273) (.lf 26895917 31057273))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_61_p15 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14051338 16244782) (.lf 16576693 19158654)) (.spT (.lf 14010172 16204754) (.lf 16528129 19110089))) (.spC (.lf 26725689 30882198) (.lf 26725689 30882198))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_61 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17647773 17647773) (.lf 19068318 21831164)) (.spT (.lf 17599559 17599559) (.lf 19021923 21784769))) (.lf 29841968 34217586)) (.spT (.spT (.lf 17527918 17527918) (.lf 18910756 21655013)) (.lf 29744054 34151317))) (.spT (.spC (.spT (.lf 17433642 17433642) (.lf 18855371 21601094)) (.spT (.lf 17340762 17340762) (.lf 18754491 21491044))) (.lf 29541544 33919272))) (.spC (.spT (.spC (.spT (.lf 17249247 17249247) (.lf 18662865 21396468)) (.spT (.lf 17159068 17159068) (.lf 18562771 21287275))) (.lf 29311217 33682301)) (.spT (.spC (.spT (.lf 17070194 17070194) (.lf 18481672 21199715)) (.spT (.lf 15725697 18075695) (.lf 18382550 21091582))) (.lf 29026643 33366268)))) (.spC (.spC (.spT (.spC (.spT (.lf 15648450 17994561) (.lf 18292252 20995634)) (.spT (.lf 15556939 17896225) (.lf 18185280 20879747))) (.lf 28879450 33201269)) (.spT (.spC (.spT (.lf 15495110 17831737) (.lf 18113005 20803402)) (.spT (.lf 15396992 17718214) (.lf 17998310 20671061))) (.lf 28654707 32970085))) (.spC (.spT (.spC (.spT (.lf 15302141 17591671) (.lf 17928367 20603076)) (.spT (.lf 15242426 17533459) (.lf 17858402 20533112))) (.lf 28404116 32689596)) (.spT (.spC (.spT (.lf 15165393 17446420) (.lf 17768149 20430914)) (.spT (.lf 15071815 17319760) (.lf 17699012 20361777))) (.lf 28210609 32580385))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15007658 17253328) (.lf 17623671 20282396)) (.spT (.lf 14949262 17196540) (.lf 17555097 20213822))) (.lf 27981220 32333077)) (.spT (.spC (.spT (.lf 14883567 17127796) (.lf 17477950 20131819)) (.spT (.lf 14811141 17048858) (.lf 17392900 20038263))) (.lf 27763362 32008760))) (.spC (.spT (.spC (.spT (.lf 14732126 16958924) (.lf 17300111 19932380)) (.spT (.lf 14674635 16903015) (.lf 17232599 19864868))) (.lf 27635626 31863952)) (.spT (.spC (.spT (.lf 14596130 16814998) (.lf 17140409 19761006)) (.spT (.lf 14553284 16773331) (.lf 17090095 19710692))) (.lf 27373710 31597043)))) (.spC (.spC (.spT (.spC (.spT (.lf 14482148 16696788) (.lf 17006559 19619791)) (.spT (.lf 14359459 16575655) (.lf 16940192 19553423))) (.spC (.lf 27252942 31521392) (.lf 27252942 31521392))) (.spT (.spC (.spT (.lf 14314391 16532864) (.lf 16887023 19501286)) (.spT (.lf 14258747 16478759) (.lf 16821379 19435642))) (.lf 27007984 31185655))) (.spC (.spT (.spC (.spT (.lf 14209884 16426346) (.lf 16763734 19373096)) (.spT (.lf 14120123 16322775) (.lf 16657840 19250911))) (.spC (.lf 26895917 31057273) (.lf 26895917 31057273))) (.spT (.spC (.spT (.lf 14051338 16244782) (.lf 16576693 19158654)) (.spT (.lf 14010172 16204754) (.lf 16528129 19110089))) (.spC (.lf 26725689 30882198) (.lf 26725689 30882198))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) c4_B2b_sub_61_p0 c4_B2b_sub_61_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) c4_B2b_sub_61_p2 c4_B2b_sub_61_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) c4_B2b_sub_61_p4 c4_B2b_sub_61_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) c4_B2b_sub_61_p6 c4_B2b_sub_61_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B2b_sub_61_p8 c4_B2b_sub_61_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B2b_sub_61_p10 c4_B2b_sub_61_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) c4_B2b_sub_61_p12 c4_B2b_sub_61_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) c4_B2b_sub_61_p14 c4_B2b_sub_61_p15))))

private theorem c4_B2b_sub_62_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13943400 16134511) (.lf 16449357 19025999)) (.spT (.lf 13882155 16066931) (.lf 16377105 18945719))) (.spC (.lf 26591333 30805522) (.lf 26591333 30805522))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_62_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13784591 15911196) (.lf 16337293 18910621)) (.spT (.lf 13801052 15992784) (.lf 16281425 18854753))) (.spC (.lf 26435979 30645268) (.lf 26435979 30645268))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_62_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13733794 15916207) (.lf 16202080 18764229)) (.spT (.lf 13630337 15750762) (.lf 16154473 18716622))) (.spC (.lf 26281380 30485792) (.lf 26281380 30485792))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_62_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13639980 15821769) (.lf 16091405 18650337)) (.spT (.lf 13580417 15756045) (.lf 16021137 18572261))) (.spC (.lf 26127838 30327405) (.lf 26127838 30327405))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_62_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13472062 15588118) (.lf 15966888 18519538)) (.spT (.lf 13419230 15529171) (.lf 15904273 18449096))) (.spC (.lf 25966160 30138820) (.lf 25966160 30138820))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_62_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13342701 15482027) (.lf 15850262 18392036)) (.spT (.lf 13297318 15438013) (.lf 15796350 18338124))) (.spC (.lf 25814459 29982341) (.lf 25814459 29982341))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_62_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13245396 15376694) (.lf 15734670 18265481)) (.spT (.lf 13206705 15308527) (.lf 15688707 18219518))) (.spC (.lf 25676106 29839630) (.lf 25676106 29839630))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_62_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13155191 15258575) (.lf 15627513 18158211)) (.spT (.lf 13110315 15207540) (.lf 15574202 18097285))) (.spC (.lf 25566298 29745138) (.lf 25566298 29745138))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_62 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13943400 16134511) (.lf 16449357 19025999)) (.spT (.lf 13882155 16066931) (.lf 16377105 18945719))) (.spC (.lf 26591333 30805522) (.lf 26591333 30805522))) (.spT (.spC (.spT (.lf 13784591 15911196) (.lf 16337293 18910621)) (.spT (.lf 13801052 15992784) (.lf 16281425 18854753))) (.spC (.lf 26435979 30645268) (.lf 26435979 30645268)))) (.spC (.spT (.spC (.spT (.lf 13733794 15916207) (.lf 16202080 18764229)) (.spT (.lf 13630337 15750762) (.lf 16154473 18716622))) (.spC (.lf 26281380 30485792) (.lf 26281380 30485792))) (.spT (.spC (.spT (.lf 13639980 15821769) (.lf 16091405 18650337)) (.spT (.lf 13580417 15756045) (.lf 16021137 18572261))) (.spC (.lf 26127838 30327405) (.lf 26127838 30327405))))) (.spC (.spC (.spT (.spC (.spT (.lf 13472062 15588118) (.lf 15966888 18519538)) (.spT (.lf 13419230 15529171) (.lf 15904273 18449096))) (.spC (.lf 25966160 30138820) (.lf 25966160 30138820))) (.spT (.spC (.spT (.lf 13342701 15482027) (.lf 15850262 18392036)) (.spT (.lf 13297318 15438013) (.lf 15796350 18338124))) (.spC (.lf 25814459 29982341) (.lf 25814459 29982341)))) (.spC (.spT (.spC (.spT (.lf 13245396 15376694) (.lf 15734670 18265481)) (.spT (.lf 13206705 15308527) (.lf 15688707 18219518))) (.spC (.lf 25676106 29839630) (.lf 25676106 29839630))) (.spT (.spC (.spT (.lf 13155191 15258575) (.lf 15627513 18158211)) (.spT (.lf 13110315 15207540) (.lf 15574202 18097285))) (.spC (.lf 25566298 29745138) (.lf 25566298 29745138)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) c4_B2b_sub_62_p0 c4_B2b_sub_62_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) c4_B2b_sub_62_p2 c4_B2b_sub_62_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) c4_B2b_sub_62_p4 c4_B2b_sub_62_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) c4_B2b_sub_62_p6 c4_B2b_sub_62_p7)))

private theorem c4_B2b_sub_63_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13037027 15129280) (.lf 15523157 18039872)) (.spT (.lf 12998870 15077220) (.lf 15477724 17979293))) (.spC (.lf 25420351 29583371) (.lf 25420351 29583371))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_63_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12960898 15022134) (.lf 15432511 17915730)) (.spT (.lf 12922927 14970328) (.lf 15387299 17855446))) (.spC (.lf 25296591 29425635) (.lf 25296591 29425635))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_63_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 12885017 14927942) (.lf 12885017 14927942)) (.lf 19434340 19434340)) (.spT (.spC (.lf 12847231 14876389) (.lf 12847231 14876389)) (.lf 19380256 19380256))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_63_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 25173071 29297881) (.spT (.lf 24781872 24781872) (.lf 25185363 29248715))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_63_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 12786214 14820129) (.lf 12786214 14820129)) (.lf 19326797 19326797)) (.spT (.spC (.lf 12765858 14786533) (.lf 12765858 14786533)) (.lf 19273954 19273954))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_63_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 25062770 29154167) (.spT (.lf 24666171 24666171) (.lf 25087246 29105216))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_63_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 12705736 14694794) (.lf 12705736 14694794)) (.lf 19221717 19221717)) (.spT (.spC (.lf 12645065 14627709) (.lf 12645065 14627709)) (.lf 19170076 19170076))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_63_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24609365 24609365) (.lf 25032279 29048713)) (.spT (.lf 24553242 24553242) (.lf 24995629 28975412))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_63_p8 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 12604653 14575120) (.lf 12604653 14575120)) (.lf 19119022 19119022)) (.spT (.spC (.lf 12573895 14523291) (.lf 12573895 14523291)) (.lf 19068546 19068546))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_63_p9 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24497790 24497790) (.lf 24939555 28913341)) (.spT (.lf 24442999 24442999) (.lf 24890750 28852334))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_63_p10 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 12537284 14479525) (.spT (.lf 12294783 12294783) (.lf 12525041 14485647))) (.lf 19018640 19018640)) (.spT (.spC (.lf 12500554 14436673) (.spT (.lf 12250741 12250741) (.lf 12488346 14436673))) (.lf 18969293 18969293))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_63_p11 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24388860 24388860) (.lf 24842655 28780785)) (.spT (.lf 24335361 24335361) (.lf 24794086 28707933))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_63_p12 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12228889 12228889) (.lf 12460049 14407609)) (.spT (.lf 12207150 12207150) (.lf 12447869 14383249))) (.lf 18920499 18920499)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_63_p13 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12185521 12185521) (.lf 12423687 14357853)) (.spT (.lf 12164003 12164003) (.lf 12405471 14333564))) (.lf 18872248 18872248)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_63_p14 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24282494 24282494) (.lf 24745802 28654124)) (.spT (.lf 24230248 24230248) (.lf 24697423 28593651))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_63 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13037027 15129280) (.lf 15523157 18039872)) (.spT (.lf 12998870 15077220) (.lf 15477724 17979293))) (.spC (.lf 25420351 29583371) (.lf 25420351 29583371))) (.spT (.spC (.spT (.lf 12960898 15022134) (.lf 15432511 17915730)) (.spT (.lf 12922927 14970328) (.lf 15387299 17855446))) (.spC (.lf 25296591 29425635) (.lf 25296591 29425635)))) (.spC (.spT (.spC (.spT (.spC (.lf 12885017 14927942) (.lf 12885017 14927942)) (.lf 19434340 19434340)) (.spT (.spC (.lf 12847231 14876389) (.lf 12847231 14876389)) (.lf 19380256 19380256))) (.spC (.lf 25173071 29297881) (.spT (.lf 24781872 24781872) (.lf 25185363 29248715)))) (.spT (.spC (.spT (.spC (.lf 12786214 14820129) (.lf 12786214 14820129)) (.lf 19326797 19326797)) (.spT (.spC (.lf 12765858 14786533) (.lf 12765858 14786533)) (.lf 19273954 19273954))) (.spC (.lf 25062770 29154167) (.spT (.lf 24666171 24666171) (.lf 25087246 29105216)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 12705736 14694794) (.lf 12705736 14694794)) (.lf 19221717 19221717)) (.spT (.spC (.lf 12645065 14627709) (.lf 12645065 14627709)) (.lf 19170076 19170076))) (.spC (.spT (.lf 24609365 24609365) (.lf 25032279 29048713)) (.spT (.lf 24553242 24553242) (.lf 24995629 28975412)))) (.spT (.spC (.spT (.spC (.lf 12604653 14575120) (.lf 12604653 14575120)) (.lf 19119022 19119022)) (.spT (.spC (.lf 12573895 14523291) (.lf 12573895 14523291)) (.lf 19068546 19068546))) (.spC (.spT (.lf 24497790 24497790) (.lf 24939555 28913341)) (.spT (.lf 24442999 24442999) (.lf 24890750 28852334))))) (.spC (.spT (.spC (.spT (.spC (.lf 12537284 14479525) (.spT (.lf 12294783 12294783) (.lf 12525041 14485647))) (.lf 19018640 19018640)) (.spT (.spC (.lf 12500554 14436673) (.spT (.lf 12250741 12250741) (.lf 12488346 14436673))) (.lf 18969293 18969293))) (.spC (.spT (.lf 24388860 24388860) (.lf 24842655 28780785)) (.spT (.lf 24335361 24335361) (.lf 24794086 28707933)))) (.spT (.spC (.spT (.spC (.spT (.lf 12228889 12228889) (.lf 12460049 14407609)) (.spT (.lf 12207150 12207150) (.lf 12447869 14383249))) (.lf 18920499 18920499)) (.spT (.spC (.spT (.lf 12185521 12185521) (.lf 12423687 14357853)) (.spT (.lf 12164003 12164003) (.lf 12405471 14333564))) (.lf 18872248 18872248))) (.spC (.spT (.lf 24282494 24282494) (.lf 24745802 28654124)) (.spT (.lf 24230248 24230248) (.lf 24697423 28593651))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B2b_sub_63_p0 c4_B2b_sub_63_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_63_p2 c4_B2b_sub_63_p3) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_63_p4 c4_B2b_sub_63_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_63_p6 c4_B2b_sub_63_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_63_p8 c4_B2b_sub_63_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2b_sub_63_p10 c4_B2b_sub_63_p11) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩) (by decide +kernel) c4_B2b_sub_63_p12 c4_B2b_sub_63_p13) c4_B2b_sub_63_p14))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17647773 17647773) (.lf 19068318 21831164)) (.spT (.lf 17599559 17599559) (.lf 19021923 21784769))) (.lf 29841968 34217586)) (.spT (.spT (.lf 17527918 17527918) (.lf 18910756 21655013)) (.lf 29744054 34151317))) (.spT (.spC (.spT (.lf 17433642 17433642) (.lf 18855371 21601094)) (.spT (.lf 17340762 17340762) (.lf 18754491 21491044))) (.lf 29541544 33919272))) (.spC (.spT (.spC (.spT (.lf 17249247 17249247) (.lf 18662865 21396468)) (.spT (.lf 17159068 17159068) (.lf 18562771 21287275))) (.lf 29311217 33682301)) (.spT (.spC (.spT (.lf 17070194 17070194) (.lf 18481672 21199715)) (.spT (.lf 15725697 18075695) (.lf 18382550 21091582))) (.lf 29026643 33366268)))) (.spC (.spC (.spT (.spC (.spT (.lf 15648450 17994561) (.lf 18292252 20995634)) (.spT (.lf 15556939 17896225) (.lf 18185280 20879747))) (.lf 28879450 33201269)) (.spT (.spC (.spT (.lf 15495110 17831737) (.lf 18113005 20803402)) (.spT (.lf 15396992 17718214) (.lf 17998310 20671061))) (.lf 28654707 32970085))) (.spC (.spT (.spC (.spT (.lf 15302141 17591671) (.lf 17928367 20603076)) (.spT (.lf 15242426 17533459) (.lf 17858402 20533112))) (.lf 28404116 32689596)) (.spT (.spC (.spT (.lf 15165393 17446420) (.lf 17768149 20430914)) (.spT (.lf 15071815 17319760) (.lf 17699012 20361777))) (.lf 28210609 32580385))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15007658 17253328) (.lf 17623671 20282396)) (.spT (.lf 14949262 17196540) (.lf 17555097 20213822))) (.lf 27981220 32333077)) (.spT (.spC (.spT (.lf 14883567 17127796) (.lf 17477950 20131819)) (.spT (.lf 14811141 17048858) (.lf 17392900 20038263))) (.lf 27763362 32008760))) (.spC (.spT (.spC (.spT (.lf 14732126 16958924) (.lf 17300111 19932380)) (.spT (.lf 14674635 16903015) (.lf 17232599 19864868))) (.lf 27635626 31863952)) (.spT (.spC (.spT (.lf 14596130 16814998) (.lf 17140409 19761006)) (.spT (.lf 14553284 16773331) (.lf 17090095 19710692))) (.lf 27373710 31597043)))) (.spC (.spC (.spT (.spC (.spT (.lf 14482148 16696788) (.lf 17006559 19619791)) (.spT (.lf 14359459 16575655) (.lf 16940192 19553423))) (.spC (.lf 27252942 31521392) (.lf 27252942 31521392))) (.spT (.spC (.spT (.lf 14314391 16532864) (.lf 16887023 19501286)) (.spT (.lf 14258747 16478759) (.lf 16821379 19435642))) (.lf 27007984 31185655))) (.spC (.spT (.spC (.spT (.lf 14209884 16426346) (.lf 16763734 19373096)) (.spT (.lf 14120123 16322775) (.lf 16657840 19250911))) (.spC (.lf 26895917 31057273) (.lf 26895917 31057273))) (.spT (.spC (.spT (.lf 14051338 16244782) (.lf 16576693 19158654)) (.spT (.lf 14010172 16204754) (.lf 16528129 19110089))) (.spC (.lf 26725689 30882198) (.lf 26725689 30882198))))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13943400 16134511) (.lf 16449357 19025999)) (.spT (.lf 13882155 16066931) (.lf 16377105 18945719))) (.spC (.lf 26591333 30805522) (.lf 26591333 30805522))) (.spT (.spC (.spT (.lf 13784591 15911196) (.lf 16337293 18910621)) (.spT (.lf 13801052 15992784) (.lf 16281425 18854753))) (.spC (.lf 26435979 30645268) (.lf 26435979 30645268)))) (.spC (.spT (.spC (.spT (.lf 13733794 15916207) (.lf 16202080 18764229)) (.spT (.lf 13630337 15750762) (.lf 16154473 18716622))) (.spC (.lf 26281380 30485792) (.lf 26281380 30485792))) (.spT (.spC (.spT (.lf 13639980 15821769) (.lf 16091405 18650337)) (.spT (.lf 13580417 15756045) (.lf 16021137 18572261))) (.spC (.lf 26127838 30327405) (.lf 26127838 30327405))))) (.spC (.spC (.spT (.spC (.spT (.lf 13472062 15588118) (.lf 15966888 18519538)) (.spT (.lf 13419230 15529171) (.lf 15904273 18449096))) (.spC (.lf 25966160 30138820) (.lf 25966160 30138820))) (.spT (.spC (.spT (.lf 13342701 15482027) (.lf 15850262 18392036)) (.spT (.lf 13297318 15438013) (.lf 15796350 18338124))) (.spC (.lf 25814459 29982341) (.lf 25814459 29982341)))) (.spC (.spT (.spC (.spT (.lf 13245396 15376694) (.lf 15734670 18265481)) (.spT (.lf 13206705 15308527) (.lf 15688707 18219518))) (.spC (.lf 25676106 29839630) (.lf 25676106 29839630))) (.spT (.spC (.spT (.lf 13155191 15258575) (.lf 15627513 18158211)) (.spT (.lf 13110315 15207540) (.lf 15574202 18097285))) (.spC (.lf 25566298 29745138) (.lf 25566298 29745138)))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13037027 15129280) (.lf 15523157 18039872)) (.spT (.lf 12998870 15077220) (.lf 15477724 17979293))) (.spC (.lf 25420351 29583371) (.lf 25420351 29583371))) (.spT (.spC (.spT (.lf 12960898 15022134) (.lf 15432511 17915730)) (.spT (.lf 12922927 14970328) (.lf 15387299 17855446))) (.spC (.lf 25296591 29425635) (.lf 25296591 29425635)))) (.spC (.spT (.spC (.spT (.spC (.lf 12885017 14927942) (.lf 12885017 14927942)) (.lf 19434340 19434340)) (.spT (.spC (.lf 12847231 14876389) (.lf 12847231 14876389)) (.lf 19380256 19380256))) (.spC (.lf 25173071 29297881) (.spT (.lf 24781872 24781872) (.lf 25185363 29248715)))) (.spT (.spC (.spT (.spC (.lf 12786214 14820129) (.lf 12786214 14820129)) (.lf 19326797 19326797)) (.spT (.spC (.lf 12765858 14786533) (.lf 12765858 14786533)) (.lf 19273954 19273954))) (.spC (.lf 25062770 29154167) (.spT (.lf 24666171 24666171) (.lf 25087246 29105216)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 12705736 14694794) (.lf 12705736 14694794)) (.lf 19221717 19221717)) (.spT (.spC (.lf 12645065 14627709) (.lf 12645065 14627709)) (.lf 19170076 19170076))) (.spC (.spT (.lf 24609365 24609365) (.lf 25032279 29048713)) (.spT (.lf 24553242 24553242) (.lf 24995629 28975412)))) (.spT (.spC (.spT (.spC (.lf 12604653 14575120) (.lf 12604653 14575120)) (.lf 19119022 19119022)) (.spT (.spC (.lf 12573895 14523291) (.lf 12573895 14523291)) (.lf 19068546 19068546))) (.spC (.spT (.lf 24497790 24497790) (.lf 24939555 28913341)) (.spT (.lf 24442999 24442999) (.lf 24890750 28852334))))) (.spC (.spT (.spC (.spT (.spC (.lf 12537284 14479525) (.spT (.lf 12294783 12294783) (.lf 12525041 14485647))) (.lf 19018640 19018640)) (.spT (.spC (.lf 12500554 14436673) (.spT (.lf 12250741 12250741) (.lf 12488346 14436673))) (.lf 18969293 18969293))) (.spC (.spT (.lf 24388860 24388860) (.lf 24842655 28780785)) (.spT (.lf 24335361 24335361) (.lf 24794086 28707933)))) (.spT (.spC (.spT (.spC (.spT (.lf 12228889 12228889) (.lf 12460049 14407609)) (.spT (.lf 12207150 12207150) (.lf 12447869 14383249))) (.lf 18920499 18920499)) (.spT (.spC (.spT (.lf 12185521 12185521) (.lf 12423687 14357853)) (.spT (.lf 12164003 12164003) (.lf 12405471 14333564))) (.lf 18872248 18872248))) (.spC (.spT (.lf 24282494 24282494) (.lf 24745802 28654124)) (.spT (.lf 24230248 24230248) (.lf 24697423 28593651))))))) = true) :=
  ⟨c4_B2b_sub_61, c4_B2b_sub_62, c4_B2b_sub_63⟩
