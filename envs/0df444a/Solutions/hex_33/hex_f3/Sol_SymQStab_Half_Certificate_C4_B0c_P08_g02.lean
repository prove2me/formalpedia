-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P08_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:24:55.657291+00:00
-- url     : https://prove2.me/submissions/f20430a8-3895-4549-8f71-8c1d7132fc81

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

private theorem c4_B0c_sub_130_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 36415472 37401075) (.lf 46921464 46921464)) (.spT (.spC (.lf 36379928 37365688) (.lf 36379928 37365688)) (.lf 46885047 46885047))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_130_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 36344418 37330336) (.lf 36344418 37330336)) (.lf 46849699 46849699)) (.spT (.spC (.lf 36326680 37292540) (.lf 36326680 37292540)) (.lf 46815402 46815402))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_130_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.lf 36291231 37257258) (.spT (.lf 34299151 34299151) (.lf 36291231 37257258))) (.lf 46782139 46782139)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_130_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34280405 34280405) (.lf 36273519 37239625)) (.spT (.lf 34261871 34261871) (.lf 36255807 37221913))) (.lf 46749893 46749893)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_130_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34243546 34243546) (.lf 36238096 37204358)) (.spT (.lf 34225430 34225430) (.lf 36220401 37186664))) (.lf 46718648 46718648)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_130_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34207519 34207519) (.lf 36202724 37166673)) (.spT (.lf 34189814 34189814) (.lf 36185039 37148987))) (.lf 46688387 46688387)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_130_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34172311 34172311) (.lf 36167395 37131435)) (.spT (.lf 34155010 34155010) (.lf 36149727 37113766))) (.lf 46659095 46659095)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_130_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34137909 34137909) (.lf 36132084 37096193)) (.spT (.lf 34121005 34121005) (.lf 36132084 37078533))) (.lf 46630756 46630756)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_130_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34104298 34104298) (.lf 36114459 37061055)) (.spT (.lf 34087787 34087787) (.lf 36096816 37043412))) (.lf 46603355 46603355)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_130_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34071468 34071468) (.lf 36079191 37023470)) (.spT (.lf 34055342 34055342) (.lf 36079191 37005836))) (.lf 46576878 46576878)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_130_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34039406 34039406) (.lf 36051986 37001171)) (.spT (.lf 34023658 34023658) (.lf 36034400 36983585))) (.lf 46551310 46551310)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_130_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34008098 34008098) (.lf 36021637 36966135)) (.spT (.lf 33992725 33992725) (.lf 36004049 36948546))) (.lf 46526637 46526637)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_130_p12 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33977535 33977535) (.lf 35999218 36931035)) (.spT (.lf 33962529 33962529) (.lf 35981658 36913474))) (.lf 46502846 46502846)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_130_p13 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33947704 33947704) (.lf 35964089 36893552)) (.spT (.lf 33933060 33933060) (.lf 35964089 36876000))) (.lf 46479923 46479923)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_130 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 36415472 37401075) (.lf 46921464 46921464)) (.spT (.spC (.lf 36379928 37365688) (.lf 36379928 37365688)) (.lf 46885047 46885047))) (.spC (.spT (.spC (.lf 36344418 37330336) (.lf 36344418 37330336)) (.lf 46849699 46849699)) (.spT (.spC (.lf 36326680 37292540) (.lf 36326680 37292540)) (.lf 46815402 46815402)))) (.spC (.spC (.spT (.spC (.lf 36291231 37257258) (.spT (.lf 34299151 34299151) (.lf 36291231 37257258))) (.lf 46782139 46782139)) (.spT (.spC (.spT (.lf 34280405 34280405) (.lf 36273519 37239625)) (.spT (.lf 34261871 34261871) (.lf 36255807 37221913))) (.lf 46749893 46749893))) (.spC (.spT (.spC (.spT (.lf 34243546 34243546) (.lf 36238096 37204358)) (.spT (.lf 34225430 34225430) (.lf 36220401 37186664))) (.lf 46718648 46718648)) (.spT (.spC (.spT (.lf 34207519 34207519) (.lf 36202724 37166673)) (.spT (.lf 34189814 34189814) (.lf 36185039 37148987))) (.lf 46688387 46688387))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34172311 34172311) (.lf 36167395 37131435)) (.spT (.lf 34155010 34155010) (.lf 36149727 37113766))) (.lf 46659095 46659095)) (.spT (.spC (.spT (.lf 34137909 34137909) (.lf 36132084 37096193)) (.spT (.lf 34121005 34121005) (.lf 36132084 37078533))) (.lf 46630756 46630756))) (.spC (.spT (.spC (.spT (.lf 34104298 34104298) (.lf 36114459 37061055)) (.spT (.lf 34087787 34087787) (.lf 36096816 37043412))) (.lf 46603355 46603355)) (.spT (.spC (.spT (.lf 34071468 34071468) (.lf 36079191 37023470)) (.spT (.lf 34055342 34055342) (.lf 36079191 37005836))) (.lf 46576878 46576878)))) (.spC (.spC (.spT (.spC (.spT (.lf 34039406 34039406) (.lf 36051986 37001171)) (.spT (.lf 34023658 34023658) (.lf 36034400 36983585))) (.lf 46551310 46551310)) (.spT (.spC (.spT (.lf 34008098 34008098) (.lf 36021637 36966135)) (.spT (.lf 33992725 33992725) (.lf 36004049 36948546))) (.lf 46526637 46526637))) (.spC (.spT (.spC (.spT (.lf 33977535 33977535) (.lf 35999218 36931035)) (.spT (.lf 33962529 33962529) (.lf 35981658 36913474))) (.lf 46502846 46502846)) (.spT (.spC (.spT (.lf 33947704 33947704) (.lf 35964089 36893552)) (.spT (.lf 33933060 33933060) (.lf 35964089 36876000))) (.lf 46479923 46479923)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) c4_B0c_sub_130_p0 c4_B0c_sub_130_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B0c_sub_130_p2 c4_B0c_sub_130_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B0c_sub_130_p4 c4_B0c_sub_130_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B0c_sub_130_p6 c4_B0c_sub_130_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B0c_sub_130_p8 c4_B0c_sub_130_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B0c_sub_130_p10 c4_B0c_sub_130_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B0c_sub_130_p12 c4_B0c_sub_130_p13))))

private theorem c4_B0c_sub_131_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33918595 33918595) (.lf 35947091 36872039)) (.spT (.lf 33904307 33904307) (.lf 35929548 36854495))) (.lf 46457855 46457855)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33890195 33890195) (.lf 35929548 36839445)) (.spT (.lf 33876259 33876259) (.lf 35912013 36821910))) (.lf 46436629 46436629)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33862496 33862496) (.lf 35894477 36802037)) (.spT (.lf 33848905 33848905) (.lf 35894477 36802037))) (.lf 46416234 46416234)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33835485 33835485) (.lf 35876959 36784597)) (.spT (.lf 33822235 33822235) (.lf 35859441 36767078))) (.lf 46396656 46396656)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33809153 33809153) (.lf 35857011 36764696)) (.spT (.lf 33796238 33796238) (.lf 35839511 36747197))) (.lf 46377885 46377885)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33783490 33783490) (.lf 35822020 36729774)) (.spT (.lf 33770906 33770906) (.lf 35822020 36712282))) (.lf 46359907 46359907)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33758486 33758486) (.lf 35804528 36709921)) (.spT (.lf 33746228 33746228) (.lf 35804528 36692438))) (.lf 46342713 46342713)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33734131 33734131) (.lf 35784617 36672605)) (.spT (.lf 33722194 33722194) (.lf 35784617 36672605))) (.lf 46326290 46326290)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33710417 33710417) (.lf 35767153 36657645)) (.spT (.lf 33698797 33698797) (.lf 35749697 36640189))) (.lf 46310629 46310629)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33687333 33687333) (.lf 35749697 36622733)) (.spT (.lf 33676025 33676025) (.lf 35749697 36622733))) (.lf 46295717 46295717)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33664872 33664872) (.lf 35727350 36600501)) (.spT (.lf 33653871 33653871) (.lf 35727350 36600501))) (.lf 46281546 46281546)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33643023 33643023) (.lf 35709914 36583140)) (.spT (.lf 33632326 33632326) (.lf 35709914 36583140))) (.lf 46268104 46268104)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p12 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33621780 33621780) (.lf 35692503 36563275)) (.spT (.lf 33611382 33611382) (.lf 35675083 36545855))) (.lf 46255382 46255382)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p13 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33601132 33601132) (.lf 35675083 36545922)) (.spT (.lf 33591030 33591030) (.lf 35675083 36528511))) (.lf 46243370 46243370)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p14 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33581073 33581073) (.lf 35657672 36528578)) (.spT (.lf 33571262 33571262) (.lf 35657672 36511175))) (.lf 46232059 46232059)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_131_p15 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 33561594 33561594) (.lf 35640270 36508733)) (.spT (.lf 33552069 33552069) (.lf 35640270 36491331))) (.lf 46221439 46221439)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_131 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33918595 33918595) (.lf 35947091 36872039)) (.spT (.lf 33904307 33904307) (.lf 35929548 36854495))) (.lf 46457855 46457855)) (.spT (.spC (.spT (.lf 33890195 33890195) (.lf 35929548 36839445)) (.spT (.lf 33876259 33876259) (.lf 35912013 36821910))) (.lf 46436629 46436629))) (.spC (.spT (.spC (.spT (.lf 33862496 33862496) (.lf 35894477 36802037)) (.spT (.lf 33848905 33848905) (.lf 35894477 36802037))) (.lf 46416234 46416234)) (.spT (.spC (.spT (.lf 33835485 33835485) (.lf 35876959 36784597)) (.spT (.lf 33822235 33822235) (.lf 35859441 36767078))) (.lf 46396656 46396656)))) (.spC (.spC (.spT (.spC (.spT (.lf 33809153 33809153) (.lf 35857011 36764696)) (.spT (.lf 33796238 33796238) (.lf 35839511 36747197))) (.lf 46377885 46377885)) (.spT (.spC (.spT (.lf 33783490 33783490) (.lf 35822020 36729774)) (.spT (.lf 33770906 33770906) (.lf 35822020 36712282))) (.lf 46359907 46359907))) (.spC (.spT (.spC (.spT (.lf 33758486 33758486) (.lf 35804528 36709921)) (.spT (.lf 33746228 33746228) (.lf 35804528 36692438))) (.lf 46342713 46342713)) (.spT (.spC (.spT (.lf 33734131 33734131) (.lf 35784617 36672605)) (.spT (.lf 33722194 33722194) (.lf 35784617 36672605))) (.lf 46326290 46326290))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33710417 33710417) (.lf 35767153 36657645)) (.spT (.lf 33698797 33698797) (.lf 35749697 36640189))) (.lf 46310629 46310629)) (.spT (.spC (.spT (.lf 33687333 33687333) (.lf 35749697 36622733)) (.spT (.lf 33676025 33676025) (.lf 35749697 36622733))) (.lf 46295717 46295717))) (.spC (.spT (.spC (.spT (.lf 33664872 33664872) (.lf 35727350 36600501)) (.spT (.lf 33653871 33653871) (.lf 35727350 36600501))) (.lf 46281546 46281546)) (.spT (.spC (.spT (.lf 33643023 33643023) (.lf 35709914 36583140)) (.spT (.lf 33632326 33632326) (.lf 35709914 36583140))) (.lf 46268104 46268104)))) (.spC (.spC (.spT (.spC (.spT (.lf 33621780 33621780) (.lf 35692503 36563275)) (.spT (.lf 33611382 33611382) (.lf 35675083 36545855))) (.lf 46255382 46255382)) (.spT (.spC (.spT (.lf 33601132 33601132) (.lf 35675083 36545922)) (.spT (.lf 33591030 33591030) (.lf 35675083 36528511))) (.lf 46243370 46243370))) (.spC (.spT (.spC (.spT (.lf 33581073 33581073) (.lf 35657672 36528578)) (.spT (.lf 33571262 33571262) (.lf 35657672 36511175))) (.lf 46232059 46232059)) (.spT (.spC (.spT (.lf 33561594 33561594) (.lf 35640270 36508733)) (.spT (.lf 33552069 33552069) (.lf 35640270 36491331))) (.lf 46221439 46221439)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B0c_sub_131_p0 c4_B0c_sub_131_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B0c_sub_131_p2 c4_B0c_sub_131_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B0c_sub_131_p4 c4_B0c_sub_131_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B0c_sub_131_p6 c4_B0c_sub_131_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) c4_B0c_sub_131_p8 c4_B0c_sub_131_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) c4_B0c_sub_131_p10 c4_B0c_sub_131_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) c4_B0c_sub_131_p12 c4_B0c_sub_131_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) c4_B0c_sub_131_p14 c4_B0c_sub_131_p15))))

private theorem c4_B0c_sub_132_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58720019 58720019) (.lf 62545501 64750028)) (.spT (.lf 58634291 58634291) (.lf 62484481 64658498))) (.lf 83506772 83506772)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58550787 58550787) (.lf 62404077 64558221)) (.spT (.lf 58469461 58469461) (.lf 62312932 64467075))) (.lf 83330072 83330072)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58390264 58390264) (.lf 62282313 64402084)) (.spT (.lf 58313153 58313153) (.lf 62161023 64280794))) (.lf 83164352 83164352)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58238082 58238082) (.lf 62100260 64220816)) (.spT (.lf 58165010 58165010) (.lf 62039733 64160289))) (.lf 83009150 83009150)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58093895 58093895) (.lf 61979249 64065651)) (.spT (.lf 58024697 58024697) (.lf 61918841 63975038))) (.lf 82864034 82864034)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57957377 57957377) (.lf 61828228 63910422)) (.spT (.lf 57891897 57891897) (.lf 61798067 63850102))) (.lf 82728596 82728596)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57828220 57828220) (.lf 61707587 63760403)) (.spT (.lf 57766311 57766311) (.lf 61677486 63700200))) (.lf 82602452 82602452)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57706134 57706134) (.lf 61617239 63635788)) (.spT (.lf 57647656 57647656) (.lf 61557125 63575674))) (.lf 82485237 82485237)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57590845 57590845) (.lf 61527896 63512560)) (.spT (.lf 57535667 57535667) (.lf 61467869 63452533))) (.lf 82376609 82376609)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57482093 57482093) (.lf 61437855 63388158)) (.spT (.lf 57430091 57430091) (.lf 61407871 63358174))) (.lf 82276244 82276244)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57379633 57379633) (.lf 61317947 63268833)) (.spT (.lf 57330689 57330689) (.lf 61258067 63208952))) (.lf 82183834 82183834)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57283232 57283232) (.lf 61258096 63174704)) (.spT (.lf 57237235 57237235) (.lf 61198274 63114881))) (.lf 82099089 82099089)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p12 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57192672 57192672) (.lf 61168566 63091830)) (.spT (.lf 57149516 57149516) (.lf 61138684 63032066))) (.lf 82021734 82021734)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p13 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57107742 57107742) (.lf 61089746 63002619)) (.spT (.lf 57067326 57067326) (.lf 61059961 62943048))) (.lf 81951508 81951508)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p14 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57028245 57028245) (.lf 61019462 62913596)) (.spT (.lf 56990475 56990475) (.lf 60989638 62853948))) (.lf 81888164 81888164)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_132_p15 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56953994 56953994) (.lf 60970649 62800614)) (.spT (.lf 56918779 56918779) (.lf 60940907 62800614))) (.lf 81831466 81831466)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_132 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58720019 58720019) (.lf 62545501 64750028)) (.spT (.lf 58634291 58634291) (.lf 62484481 64658498))) (.lf 83506772 83506772)) (.spT (.spC (.spT (.lf 58550787 58550787) (.lf 62404077 64558221)) (.spT (.lf 58469461 58469461) (.lf 62312932 64467075))) (.lf 83330072 83330072))) (.spC (.spT (.spC (.spT (.lf 58390264 58390264) (.lf 62282313 64402084)) (.spT (.lf 58313153 58313153) (.lf 62161023 64280794))) (.lf 83164352 83164352)) (.spT (.spC (.spT (.lf 58238082 58238082) (.lf 62100260 64220816)) (.spT (.lf 58165010 58165010) (.lf 62039733 64160289))) (.lf 83009150 83009150)))) (.spC (.spC (.spT (.spC (.spT (.lf 58093895 58093895) (.lf 61979249 64065651)) (.spT (.lf 58024697 58024697) (.lf 61918841 63975038))) (.lf 82864034 82864034)) (.spT (.spC (.spT (.lf 57957377 57957377) (.lf 61828228 63910422)) (.spT (.lf 57891897 57891897) (.lf 61798067 63850102))) (.lf 82728596 82728596))) (.spC (.spT (.spC (.spT (.lf 57828220 57828220) (.lf 61707587 63760403)) (.spT (.lf 57766311 57766311) (.lf 61677486 63700200))) (.lf 82602452 82602452)) (.spT (.spC (.spT (.lf 57706134 57706134) (.lf 61617239 63635788)) (.spT (.lf 57647656 57647656) (.lf 61557125 63575674))) (.lf 82485237 82485237))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57590845 57590845) (.lf 61527896 63512560)) (.spT (.lf 57535667 57535667) (.lf 61467869 63452533))) (.lf 82376609 82376609)) (.spT (.spC (.spT (.lf 57482093 57482093) (.lf 61437855 63388158)) (.spT (.lf 57430091 57430091) (.lf 61407871 63358174))) (.lf 82276244 82276244))) (.spC (.spT (.spC (.spT (.lf 57379633 57379633) (.lf 61317947 63268833)) (.spT (.lf 57330689 57330689) (.lf 61258067 63208952))) (.lf 82183834 82183834)) (.spT (.spC (.spT (.lf 57283232 57283232) (.lf 61258096 63174704)) (.spT (.lf 57237235 57237235) (.lf 61198274 63114881))) (.lf 82099089 82099089)))) (.spC (.spC (.spT (.spC (.spT (.lf 57192672 57192672) (.lf 61168566 63091830)) (.spT (.lf 57149516 57149516) (.lf 61138684 63032066))) (.lf 82021734 82021734)) (.spT (.spC (.spT (.lf 57107742 57107742) (.lf 61089746 63002619)) (.spT (.lf 57067326 57067326) (.lf 61059961 62943048))) (.lf 81951508 81951508))) (.spC (.spT (.spC (.spT (.lf 57028245 57028245) (.lf 61019462 62913596)) (.spT (.lf 56990475 56990475) (.lf 60989638 62853948))) (.lf 81888164 81888164)) (.spT (.spC (.spT (.lf 56953994 56953994) (.lf 60970649 62800614)) (.spT (.lf 56918779 56918779) (.lf 60940907 62800614))) (.lf 81831466 81831466)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) c4_B0c_sub_132_p0 c4_B0c_sub_132_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) c4_B0c_sub_132_p2 c4_B0c_sub_132_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) c4_B0c_sub_132_p4 c4_B0c_sub_132_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) c4_B0c_sub_132_p6 c4_B0c_sub_132_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) c4_B0c_sub_132_p8 c4_B0c_sub_132_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) c4_B0c_sub_132_p10 c4_B0c_sub_132_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) c4_B0c_sub_132_p12 c4_B0c_sub_132_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) c4_B0c_sub_132_p14 c4_B0c_sub_132_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 36415472 37401075) (.lf 46921464 46921464)) (.spT (.spC (.lf 36379928 37365688) (.lf 36379928 37365688)) (.lf 46885047 46885047))) (.spC (.spT (.spC (.lf 36344418 37330336) (.lf 36344418 37330336)) (.lf 46849699 46849699)) (.spT (.spC (.lf 36326680 37292540) (.lf 36326680 37292540)) (.lf 46815402 46815402)))) (.spC (.spC (.spT (.spC (.lf 36291231 37257258) (.spT (.lf 34299151 34299151) (.lf 36291231 37257258))) (.lf 46782139 46782139)) (.spT (.spC (.spT (.lf 34280405 34280405) (.lf 36273519 37239625)) (.spT (.lf 34261871 34261871) (.lf 36255807 37221913))) (.lf 46749893 46749893))) (.spC (.spT (.spC (.spT (.lf 34243546 34243546) (.lf 36238096 37204358)) (.spT (.lf 34225430 34225430) (.lf 36220401 37186664))) (.lf 46718648 46718648)) (.spT (.spC (.spT (.lf 34207519 34207519) (.lf 36202724 37166673)) (.spT (.lf 34189814 34189814) (.lf 36185039 37148987))) (.lf 46688387 46688387))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34172311 34172311) (.lf 36167395 37131435)) (.spT (.lf 34155010 34155010) (.lf 36149727 37113766))) (.lf 46659095 46659095)) (.spT (.spC (.spT (.lf 34137909 34137909) (.lf 36132084 37096193)) (.spT (.lf 34121005 34121005) (.lf 36132084 37078533))) (.lf 46630756 46630756))) (.spC (.spT (.spC (.spT (.lf 34104298 34104298) (.lf 36114459 37061055)) (.spT (.lf 34087787 34087787) (.lf 36096816 37043412))) (.lf 46603355 46603355)) (.spT (.spC (.spT (.lf 34071468 34071468) (.lf 36079191 37023470)) (.spT (.lf 34055342 34055342) (.lf 36079191 37005836))) (.lf 46576878 46576878)))) (.spC (.spC (.spT (.spC (.spT (.lf 34039406 34039406) (.lf 36051986 37001171)) (.spT (.lf 34023658 34023658) (.lf 36034400 36983585))) (.lf 46551310 46551310)) (.spT (.spC (.spT (.lf 34008098 34008098) (.lf 36021637 36966135)) (.spT (.lf 33992725 33992725) (.lf 36004049 36948546))) (.lf 46526637 46526637))) (.spC (.spT (.spC (.spT (.lf 33977535 33977535) (.lf 35999218 36931035)) (.spT (.lf 33962529 33962529) (.lf 35981658 36913474))) (.lf 46502846 46502846)) (.spT (.spC (.spT (.lf 33947704 33947704) (.lf 35964089 36893552)) (.spT (.lf 33933060 33933060) (.lf 35964089 36876000))) (.lf 46479923 46479923)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33918595 33918595) (.lf 35947091 36872039)) (.spT (.lf 33904307 33904307) (.lf 35929548 36854495))) (.lf 46457855 46457855)) (.spT (.spC (.spT (.lf 33890195 33890195) (.lf 35929548 36839445)) (.spT (.lf 33876259 33876259) (.lf 35912013 36821910))) (.lf 46436629 46436629))) (.spC (.spT (.spC (.spT (.lf 33862496 33862496) (.lf 35894477 36802037)) (.spT (.lf 33848905 33848905) (.lf 35894477 36802037))) (.lf 46416234 46416234)) (.spT (.spC (.spT (.lf 33835485 33835485) (.lf 35876959 36784597)) (.spT (.lf 33822235 33822235) (.lf 35859441 36767078))) (.lf 46396656 46396656)))) (.spC (.spC (.spT (.spC (.spT (.lf 33809153 33809153) (.lf 35857011 36764696)) (.spT (.lf 33796238 33796238) (.lf 35839511 36747197))) (.lf 46377885 46377885)) (.spT (.spC (.spT (.lf 33783490 33783490) (.lf 35822020 36729774)) (.spT (.lf 33770906 33770906) (.lf 35822020 36712282))) (.lf 46359907 46359907))) (.spC (.spT (.spC (.spT (.lf 33758486 33758486) (.lf 35804528 36709921)) (.spT (.lf 33746228 33746228) (.lf 35804528 36692438))) (.lf 46342713 46342713)) (.spT (.spC (.spT (.lf 33734131 33734131) (.lf 35784617 36672605)) (.spT (.lf 33722194 33722194) (.lf 35784617 36672605))) (.lf 46326290 46326290))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 33710417 33710417) (.lf 35767153 36657645)) (.spT (.lf 33698797 33698797) (.lf 35749697 36640189))) (.lf 46310629 46310629)) (.spT (.spC (.spT (.lf 33687333 33687333) (.lf 35749697 36622733)) (.spT (.lf 33676025 33676025) (.lf 35749697 36622733))) (.lf 46295717 46295717))) (.spC (.spT (.spC (.spT (.lf 33664872 33664872) (.lf 35727350 36600501)) (.spT (.lf 33653871 33653871) (.lf 35727350 36600501))) (.lf 46281546 46281546)) (.spT (.spC (.spT (.lf 33643023 33643023) (.lf 35709914 36583140)) (.spT (.lf 33632326 33632326) (.lf 35709914 36583140))) (.lf 46268104 46268104)))) (.spC (.spC (.spT (.spC (.spT (.lf 33621780 33621780) (.lf 35692503 36563275)) (.spT (.lf 33611382 33611382) (.lf 35675083 36545855))) (.lf 46255382 46255382)) (.spT (.spC (.spT (.lf 33601132 33601132) (.lf 35675083 36545922)) (.spT (.lf 33591030 33591030) (.lf 35675083 36528511))) (.lf 46243370 46243370))) (.spC (.spT (.spC (.spT (.lf 33581073 33581073) (.lf 35657672 36528578)) (.spT (.lf 33571262 33571262) (.lf 35657672 36511175))) (.lf 46232059 46232059)) (.spT (.spC (.spT (.lf 33561594 33561594) (.lf 35640270 36508733)) (.spT (.lf 33552069 33552069) (.lf 35640270 36491331))) (.lf 46221439 46221439)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 58720019 58720019) (.lf 62545501 64750028)) (.spT (.lf 58634291 58634291) (.lf 62484481 64658498))) (.lf 83506772 83506772)) (.spT (.spC (.spT (.lf 58550787 58550787) (.lf 62404077 64558221)) (.spT (.lf 58469461 58469461) (.lf 62312932 64467075))) (.lf 83330072 83330072))) (.spC (.spT (.spC (.spT (.lf 58390264 58390264) (.lf 62282313 64402084)) (.spT (.lf 58313153 58313153) (.lf 62161023 64280794))) (.lf 83164352 83164352)) (.spT (.spC (.spT (.lf 58238082 58238082) (.lf 62100260 64220816)) (.spT (.lf 58165010 58165010) (.lf 62039733 64160289))) (.lf 83009150 83009150)))) (.spC (.spC (.spT (.spC (.spT (.lf 58093895 58093895) (.lf 61979249 64065651)) (.spT (.lf 58024697 58024697) (.lf 61918841 63975038))) (.lf 82864034 82864034)) (.spT (.spC (.spT (.lf 57957377 57957377) (.lf 61828228 63910422)) (.spT (.lf 57891897 57891897) (.lf 61798067 63850102))) (.lf 82728596 82728596))) (.spC (.spT (.spC (.spT (.lf 57828220 57828220) (.lf 61707587 63760403)) (.spT (.lf 57766311 57766311) (.lf 61677486 63700200))) (.lf 82602452 82602452)) (.spT (.spC (.spT (.lf 57706134 57706134) (.lf 61617239 63635788)) (.spT (.lf 57647656 57647656) (.lf 61557125 63575674))) (.lf 82485237 82485237))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57590845 57590845) (.lf 61527896 63512560)) (.spT (.lf 57535667 57535667) (.lf 61467869 63452533))) (.lf 82376609 82376609)) (.spT (.spC (.spT (.lf 57482093 57482093) (.lf 61437855 63388158)) (.spT (.lf 57430091 57430091) (.lf 61407871 63358174))) (.lf 82276244 82276244))) (.spC (.spT (.spC (.spT (.lf 57379633 57379633) (.lf 61317947 63268833)) (.spT (.lf 57330689 57330689) (.lf 61258067 63208952))) (.lf 82183834 82183834)) (.spT (.spC (.spT (.lf 57283232 57283232) (.lf 61258096 63174704)) (.spT (.lf 57237235 57237235) (.lf 61198274 63114881))) (.lf 82099089 82099089)))) (.spC (.spC (.spT (.spC (.spT (.lf 57192672 57192672) (.lf 61168566 63091830)) (.spT (.lf 57149516 57149516) (.lf 61138684 63032066))) (.lf 82021734 82021734)) (.spT (.spC (.spT (.lf 57107742 57107742) (.lf 61089746 63002619)) (.spT (.lf 57067326 57067326) (.lf 61059961 62943048))) (.lf 81951508 81951508))) (.spC (.spT (.spC (.spT (.lf 57028245 57028245) (.lf 61019462 62913596)) (.spT (.lf 56990475 56990475) (.lf 60989638 62853948))) (.lf 81888164 81888164)) (.spT (.spC (.spT (.lf 56953994 56953994) (.lf 60970649 62800614)) (.spT (.lf 56918779 56918779) (.lf 60940907 62800614))) (.lf 81831466 81831466)))))) = true) :=
  ⟨c4_B0c_sub_130, c4_B0c_sub_131, c4_B0c_sub_132⟩
