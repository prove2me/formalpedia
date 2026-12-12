-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P05_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:37:44.271319+00:00
-- url     : https://prove2.me/submissions/944a2cd5-635e-4d7c-9ff6-6760d2670867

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

private theorem c4_B0d_sub_99_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 33667717 35212091) (.lf 33667717 35212091)) (.lf 44528947 44528947)) (.spT (.spC (.lf 33526851 35071667) (.lf 33526851 35071667)) (.lf 44445261 44445261))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_99_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 33477747 35060351) (.lf 33477747 35060351)) (.lf 44363820 44363820)) (.spT (.spC (.lf 33412425 34920406) (.lf 33412425 34920406)) (.lf 44284568 44284568))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_99_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 33347317 34911840) (.lf 33379882 34846709)) (.lf 44207451 44207451)) (.spT (.spC (.lf 33282249 34697816) (.lf 33282249 34697816)) (.lf 44132417 44132417))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_99_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 33233503 34630861) (.lf 33233503 34630861)) (.lf 44059415 44059415)) (.spT (.spC (.lf 33168657 34566597) (.lf 33168657 34566597)) (.lf 43988396 43988396))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_99_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 33120499 34500214) (.lf 33120499 34500214)) (.lf 43919313 43919313)) (.spT (.spC (.lf 33072030 34433633) (.spT (.lf 31294288 31294288) (.lf 33055882 34482078))) (.lf 43852121 43852121))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_99_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.lf 33023640 34385685) (.spT (.lf 31234564 31234564) (.lf 32991390 34417935))) (.lf 43786776 43786776)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_99_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31205242 31205242) (.lf 32975289 34383671)) (.spT (.lf 31176274 31176274) (.lf 32943087 34351469))) (.lf 43723234 43723234)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_99_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31147656 31147656) (.lf 32910923 34329269)) (.spT (.lf 31119384 31119384) (.lf 32894845 34281036))) (.lf 43661454 43661454)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_99_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31091454 31091454) (.lf 32862761 34269543)) (.spT (.lf 31063863 31063863) (.lf 32846706 34237435))) (.lf 43601396 43601396)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_99_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 31036606 31036606) (.lf 32814677 34205751)) (.spT (.lf 31009680 31009680) (.lf 32798646 34173690))) (.lf 43543022 43543022)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_99_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 30983081 30983081) (.lf 32750624 34142036)) (.spT (.lf 30956805 30956805) (.lf 32734617 34110022))) (.lf 43486293 43486293)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_99 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 33667717 35212091) (.lf 33667717 35212091)) (.lf 44528947 44528947)) (.spT (.spC (.lf 33526851 35071667) (.lf 33526851 35071667)) (.lf 44445261 44445261))) (.spC (.spT (.spC (.lf 33477747 35060351) (.lf 33477747 35060351)) (.lf 44363820 44363820)) (.spT (.spC (.lf 33412425 34920406) (.lf 33412425 34920406)) (.lf 44284568 44284568)))) (.spC (.spC (.spT (.spC (.lf 33347317 34911840) (.lf 33379882 34846709)) (.lf 44207451 44207451)) (.spT (.spC (.lf 33282249 34697816) (.lf 33282249 34697816)) (.lf 44132417 44132417))) (.spC (.spT (.spC (.lf 33233503 34630861) (.lf 33233503 34630861)) (.lf 44059415 44059415)) (.spT (.spC (.lf 33168657 34566597) (.lf 33168657 34566597)) (.lf 43988396 43988396))))) (.spC (.spC (.spC (.spT (.spC (.lf 33120499 34500214) (.lf 33120499 34500214)) (.lf 43919313 43919313)) (.spT (.spC (.lf 33072030 34433633) (.spT (.lf 31294288 31294288) (.lf 33055882 34482078))) (.lf 43852121 43852121))) (.spC (.spT (.spC (.lf 33023640 34385685) (.spT (.lf 31234564 31234564) (.lf 32991390 34417935))) (.lf 43786776 43786776)) (.spT (.spC (.spT (.lf 31205242 31205242) (.lf 32975289 34383671)) (.spT (.lf 31176274 31176274) (.lf 32943087 34351469))) (.lf 43723234 43723234)))) (.spC (.spC (.spT (.spC (.spT (.lf 31147656 31147656) (.lf 32910923 34329269)) (.spT (.lf 31119384 31119384) (.lf 32894845 34281036))) (.lf 43661454 43661454)) (.spT (.spC (.spT (.lf 31091454 31091454) (.lf 32862761 34269543)) (.spT (.lf 31063863 31063863) (.lf 32846706 34237435))) (.lf 43601396 43601396))) (.spC (.spT (.spC (.spT (.lf 31036606 31036606) (.lf 32814677 34205751)) (.spT (.lf 31009680 31009680) (.lf 32798646 34173690))) (.lf 43543022 43543022)) (.spT (.spC (.spT (.lf 30983081 30983081) (.lf 32750624 34142036)) (.spT (.lf 30956805 30956805) (.lf 32734617 34110022))) (.lf 43486293 43486293)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) c4_B0d_sub_99_p0 c4_B0d_sub_99_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) c4_B0d_sub_99_p2 c4_B0d_sub_99_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) c4_B0d_sub_99_p4 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) c4_B0d_sub_99_p5 c4_B0d_sub_99_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) c4_B0d_sub_99_p7 c4_B0d_sub_99_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) c4_B0d_sub_99_p9 c4_B0d_sub_99_p10))))

private theorem c4_B0d_sub_100_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 64403504 64403504) (.lf 68330317 71600022)) (.spT (.lf 64208172 64208172) (.lf 68130326 71366699))) (.spT (.lf 63921442 63921442) (.lf 67864840 71068076))) (.lf 91970303 91970303)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63550452 63550452) (.lf 67468865 70635722)) (.spT (.lf 63191875 63191875) (.lf 67107190 70241167))) (.lf 90998036 90998036)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62845180 62845180) (.lf 66748230 69887937)) (.spT (.lf 62509863 62509863) (.lf 66422946 69497597))) (.lf 90091304 90091304)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62185450 62185450) (.lf 66099371 69127037)) (.spT (.lf 61871492 61871492) (.lf 65776935 68772357))) (.lf 89244664 89244664)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61567566 61567566) (.lf 65470813 68429091)) (.spT (.lf 61273269 61273269) (.lf 65183800 68110187))) (.lf 88453266 88453266)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60988224 60988224) (.lf 64897625 67819218)) (.spT (.lf 60712068 60712068) (.lf 64581513 67503107))) (.lf 87712770 87712770)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60444462 60444462) (.lf 64279329 67252028)) (.spT (.lf 60185082 60185082) (.lf 64028971 66970376))) (.lf 87019284 87019284)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59933618 59933618) (.lf 63748095 66704608)) (.spT (.lf 59689780 59689780) (.lf 63499806 66456320))) (.lf 86369306 86369306)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59453290 59453290) (.lf 63207314 66173286)) (.spT (.lf 59223883 59223883) (.lf 63022497 65957666))) (.lf 85759676 85759676)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59001307 59001307) (.lf 62776704 65715571)) (.spT (.lf 58785322 58785322) (.lf 62531961 65470827))) (.lf 85187537 85187537)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58575700 58575700) (.lf 62288250 65231031)) (.spT (.lf 58372223 58372223) (.lf 62105943 65048724))) (.lf 84650296 84650296)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58174683 58174683) (.lf 61863901 64810329)) (.spT (.lf 57982881 57982881) (.lf 61682836 64629264))) (.lf 84145600 84145600)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p12 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57796627 57796627) (.lf 61503646 64458375)) (.spT (.lf 57615740 57615740) (.lf 61293531 64248260))) (.lf 83671303 83671303)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p13 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57440048 57440048) (.lf 61114383 64072648)) (.spT (.lf 57269382 57269382) (.lf 60935424 63893689))) (.lf 83225446 83225446)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p14 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57103586 57103586) (.lf 60757432 63718672)) (.spT (.lf 56942507 56942507) (.lf 60579432 63540671))) (.lf 82806239 82806239)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_100_p15 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56785999 56785999) (.lf 60402472 63366938)) (.spT (.lf 56633922 56633922) (.lf 60225511 63189977))) (.lf 82412041 82412041)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_100 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 64403504 64403504) (.lf 68330317 71600022)) (.spT (.lf 64208172 64208172) (.lf 68130326 71366699))) (.spT (.lf 63921442 63921442) (.lf 67864840 71068076))) (.lf 91970303 91970303)) (.spT (.spC (.spT (.lf 63550452 63550452) (.lf 67468865 70635722)) (.spT (.lf 63191875 63191875) (.lf 67107190 70241167))) (.lf 90998036 90998036))) (.spC (.spT (.spC (.spT (.lf 62845180 62845180) (.lf 66748230 69887937)) (.spT (.lf 62509863 62509863) (.lf 66422946 69497597))) (.lf 90091304 90091304)) (.spT (.spC (.spT (.lf 62185450 62185450) (.lf 66099371 69127037)) (.spT (.lf 61871492 61871492) (.lf 65776935 68772357))) (.lf 89244664 89244664)))) (.spC (.spC (.spT (.spC (.spT (.lf 61567566 61567566) (.lf 65470813 68429091)) (.spT (.lf 61273269 61273269) (.lf 65183800 68110187))) (.lf 88453266 88453266)) (.spT (.spC (.spT (.lf 60988224 60988224) (.lf 64897625 67819218)) (.spT (.lf 60712068 60712068) (.lf 64581513 67503107))) (.lf 87712770 87712770))) (.spC (.spT (.spC (.spT (.lf 60444462 60444462) (.lf 64279329 67252028)) (.spT (.lf 60185082 60185082) (.lf 64028971 66970376))) (.lf 87019284 87019284)) (.spT (.spC (.spT (.lf 59933618 59933618) (.lf 63748095 66704608)) (.spT (.lf 59689780 59689780) (.lf 63499806 66456320))) (.lf 86369306 86369306))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59453290 59453290) (.lf 63207314 66173286)) (.spT (.lf 59223883 59223883) (.lf 63022497 65957666))) (.lf 85759676 85759676)) (.spT (.spC (.spT (.lf 59001307 59001307) (.lf 62776704 65715571)) (.spT (.lf 58785322 58785322) (.lf 62531961 65470827))) (.lf 85187537 85187537))) (.spC (.spT (.spC (.spT (.lf 58575700 58575700) (.lf 62288250 65231031)) (.spT (.lf 58372223 58372223) (.lf 62105943 65048724))) (.lf 84650296 84650296)) (.spT (.spC (.spT (.lf 58174683 58174683) (.lf 61863901 64810329)) (.spT (.lf 57982881 57982881) (.lf 61682836 64629264))) (.lf 84145600 84145600)))) (.spC (.spC (.spT (.spC (.spT (.lf 57796627 57796627) (.lf 61503646 64458375)) (.spT (.lf 57615740 57615740) (.lf 61293531 64248260))) (.lf 83671303 83671303)) (.spT (.spC (.spT (.lf 57440048 57440048) (.lf 61114383 64072648)) (.spT (.lf 57269382 57269382) (.lf 60935424 63893689))) (.lf 83225446 83225446))) (.spC (.spT (.spC (.spT (.lf 57103586 57103586) (.lf 60757432 63718672)) (.spT (.lf 56942507 56942507) (.lf 60579432 63540671))) (.lf 82806239 82806239)) (.spT (.spC (.spT (.lf 56785999 56785999) (.lf 60402472 63366938)) (.spT (.lf 56633922 56633922) (.lf 60225511 63189977))) (.lf 82412041 82412041)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B0d_sub_100_p0 c4_B0d_sub_100_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) c4_B0d_sub_100_p2 c4_B0d_sub_100_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) c4_B0d_sub_100_p4 c4_B0d_sub_100_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) c4_B0d_sub_100_p6 c4_B0d_sub_100_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) c4_B0d_sub_100_p8 c4_B0d_sub_100_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) c4_B0d_sub_100_p10 c4_B0d_sub_100_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) c4_B0d_sub_100_p12 c4_B0d_sub_100_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) c4_B0d_sub_100_p14 c4_B0d_sub_100_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 33667717 35212091) (.lf 33667717 35212091)) (.lf 44528947 44528947)) (.spT (.spC (.lf 33526851 35071667) (.lf 33526851 35071667)) (.lf 44445261 44445261))) (.spC (.spT (.spC (.lf 33477747 35060351) (.lf 33477747 35060351)) (.lf 44363820 44363820)) (.spT (.spC (.lf 33412425 34920406) (.lf 33412425 34920406)) (.lf 44284568 44284568)))) (.spC (.spC (.spT (.spC (.lf 33347317 34911840) (.lf 33379882 34846709)) (.lf 44207451 44207451)) (.spT (.spC (.lf 33282249 34697816) (.lf 33282249 34697816)) (.lf 44132417 44132417))) (.spC (.spT (.spC (.lf 33233503 34630861) (.lf 33233503 34630861)) (.lf 44059415 44059415)) (.spT (.spC (.lf 33168657 34566597) (.lf 33168657 34566597)) (.lf 43988396 43988396))))) (.spC (.spC (.spC (.spT (.spC (.lf 33120499 34500214) (.lf 33120499 34500214)) (.lf 43919313 43919313)) (.spT (.spC (.lf 33072030 34433633) (.spT (.lf 31294288 31294288) (.lf 33055882 34482078))) (.lf 43852121 43852121))) (.spC (.spT (.spC (.lf 33023640 34385685) (.spT (.lf 31234564 31234564) (.lf 32991390 34417935))) (.lf 43786776 43786776)) (.spT (.spC (.spT (.lf 31205242 31205242) (.lf 32975289 34383671)) (.spT (.lf 31176274 31176274) (.lf 32943087 34351469))) (.lf 43723234 43723234)))) (.spC (.spC (.spT (.spC (.spT (.lf 31147656 31147656) (.lf 32910923 34329269)) (.spT (.lf 31119384 31119384) (.lf 32894845 34281036))) (.lf 43661454 43661454)) (.spT (.spC (.spT (.lf 31091454 31091454) (.lf 32862761 34269543)) (.spT (.lf 31063863 31063863) (.lf 32846706 34237435))) (.lf 43601396 43601396))) (.spC (.spT (.spC (.spT (.lf 31036606 31036606) (.lf 32814677 34205751)) (.spT (.lf 31009680 31009680) (.lf 32798646 34173690))) (.lf 43543022 43543022)) (.spT (.spC (.spT (.lf 30983081 30983081) (.lf 32750624 34142036)) (.spT (.lf 30956805 30956805) (.lf 32734617 34110022))) (.lf 43486293 43486293)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 64403504 64403504) (.lf 68330317 71600022)) (.spT (.lf 64208172 64208172) (.lf 68130326 71366699))) (.spT (.lf 63921442 63921442) (.lf 67864840 71068076))) (.lf 91970303 91970303)) (.spT (.spC (.spT (.lf 63550452 63550452) (.lf 67468865 70635722)) (.spT (.lf 63191875 63191875) (.lf 67107190 70241167))) (.lf 90998036 90998036))) (.spC (.spT (.spC (.spT (.lf 62845180 62845180) (.lf 66748230 69887937)) (.spT (.lf 62509863 62509863) (.lf 66422946 69497597))) (.lf 90091304 90091304)) (.spT (.spC (.spT (.lf 62185450 62185450) (.lf 66099371 69127037)) (.spT (.lf 61871492 61871492) (.lf 65776935 68772357))) (.lf 89244664 89244664)))) (.spC (.spC (.spT (.spC (.spT (.lf 61567566 61567566) (.lf 65470813 68429091)) (.spT (.lf 61273269 61273269) (.lf 65183800 68110187))) (.lf 88453266 88453266)) (.spT (.spC (.spT (.lf 60988224 60988224) (.lf 64897625 67819218)) (.spT (.lf 60712068 60712068) (.lf 64581513 67503107))) (.lf 87712770 87712770))) (.spC (.spT (.spC (.spT (.lf 60444462 60444462) (.lf 64279329 67252028)) (.spT (.lf 60185082 60185082) (.lf 64028971 66970376))) (.lf 87019284 87019284)) (.spT (.spC (.spT (.lf 59933618 59933618) (.lf 63748095 66704608)) (.spT (.lf 59689780 59689780) (.lf 63499806 66456320))) (.lf 86369306 86369306))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59453290 59453290) (.lf 63207314 66173286)) (.spT (.lf 59223883 59223883) (.lf 63022497 65957666))) (.lf 85759676 85759676)) (.spT (.spC (.spT (.lf 59001307 59001307) (.lf 62776704 65715571)) (.spT (.lf 58785322 58785322) (.lf 62531961 65470827))) (.lf 85187537 85187537))) (.spC (.spT (.spC (.spT (.lf 58575700 58575700) (.lf 62288250 65231031)) (.spT (.lf 58372223 58372223) (.lf 62105943 65048724))) (.lf 84650296 84650296)) (.spT (.spC (.spT (.lf 58174683 58174683) (.lf 61863901 64810329)) (.spT (.lf 57982881 57982881) (.lf 61682836 64629264))) (.lf 84145600 84145600)))) (.spC (.spC (.spT (.spC (.spT (.lf 57796627 57796627) (.lf 61503646 64458375)) (.spT (.lf 57615740 57615740) (.lf 61293531 64248260))) (.lf 83671303 83671303)) (.spT (.spC (.spT (.lf 57440048 57440048) (.lf 61114383 64072648)) (.spT (.lf 57269382 57269382) (.lf 60935424 63893689))) (.lf 83225446 83225446))) (.spC (.spT (.spC (.spT (.lf 57103586 57103586) (.lf 60757432 63718672)) (.spT (.lf 56942507 56942507) (.lf 60579432 63540671))) (.lf 82806239 82806239)) (.spT (.spC (.spT (.lf 56785999 56785999) (.lf 60402472 63366938)) (.spT (.lf 56633922 56633922) (.lf 60225511 63189977))) (.lf 82412041 82412041)))))) = true) :=
  ⟨c4_B0d_sub_99, c4_B0d_sub_100⟩
