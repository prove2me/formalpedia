-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:25:42.548031+00:00
-- url     : https://prove2.me/submissions/a4962b2d-fe9f-4fd1-8611-74acde46b518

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_64_p0 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13891924 17943291) (.lf 16238961 20988096)) (.spT (.lf 13878371 17914576) (.lf 16223118 20956410))) (.lf 25727572 33341709)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p1 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13808244 17821720) (.lf 16215185 20925408)) (.spT (.lf 13781301 17796137) (.lf 16183546 20893769))) (.lf 25689903 33260933)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p2 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13774605 17771568) (.lf 16175682 20867695)) (.spT (.lf 13761153 17727202) (.lf 16159886 20820305))) (.lf 25652345 33190611)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p3 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13741005 17700850) (.lf 16136226 20789425)) (.spT (.lf 13727573 17672323) (.lf 16120452 20757878))) (.lf 25614786 33110072)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p4 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13707516 17630370) (.lf 16096900 20711417)) (.spT (.lf 13694104 17617634) (.lf 16081149 20695667))) (.lf 25577362 33029814)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p5 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13687446 17572613) (.lf 16073332 20649149)) (.spT (.lf 13660661 17547179) (.lf 16041877 20617695))) (.lf 25539914 32949510)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p6 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13660726 17529561) (.lf 16041954 20600091)) (.spT (.lf 13633993 17488480) (.lf 16010560 20553001))) (.lf 25490055 32876439)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p7 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13620678 17467961) (.lf 15994925 20529489)) (.spT (.lf 13607325 17439600) (.lf 15979244 20498127))) (.lf 25465163 32809531)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p8 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13595298 17406175) (.lf 15965121 20461999)) (.spT (.lf 13582099 17378142) (.lf 15949621 20430999))) (.lf 25589745 32739990)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p9 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13568842 17357394) (.lf 15934053 20407271)) (.spT (.lf 13555655 17329388) (.lf 15918568 20376301))) (.lf 25564767 32673278)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p10 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13535789 17297621) (.lf 15895238 20340069)) (.spT (.lf 13522622 17269656) (.lf 15879776 20309144))) (.lf 25446518 32603561)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p11 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13450265 17186455) (.lf 15867593 20285594)) (.spT (.lf 13499026 17158435) (.lf 15852067 20254542))) (.lf 25502396 32537044)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p12 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13427850 17124784) (.lf 15841150 20218759)) (.spT (.lf 13408238 17098454) (.lf 15818013 20187909))) (.lf 25465208 32467846)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p13 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13456863 17073178) (.lf 15802555 20159615)) (.spT (.lf 13443747 17053083) (.lf 15787152 20136512))) (.lf 25427924 32398469)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p14 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13369036 17023160) (.lf 15771765 20103583)) (.spT (.lf 13355993 16995391) (.lf 15756378 20072809))) (.lf 25403141 32332236)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_64_p15 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13349471 16968707) (.lf 15748685 20044622)) (.spT (.lf 13336447 16948661) (.lf 15733320 20021575))) (.lf 25365965 32303198)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_64 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13891924 17943291) (.lf 16238961 20988096)) (.spT (.lf 13878371 17914576) (.lf 16223118 20956410))) (.lf 25727572 33341709)) (.spT (.spC (.spT (.lf 13808244 17821720) (.lf 16215185 20925408)) (.spT (.lf 13781301 17796137) (.lf 16183546 20893769))) (.lf 25689903 33260933))) (.spC (.spT (.spC (.spT (.lf 13774605 17771568) (.lf 16175682 20867695)) (.spT (.lf 13761153 17727202) (.lf 16159886 20820305))) (.lf 25652345 33190611)) (.spT (.spC (.spT (.lf 13741005 17700850) (.lf 16136226 20789425)) (.spT (.lf 13727573 17672323) (.lf 16120452 20757878))) (.lf 25614786 33110072)))) (.spC (.spC (.spT (.spC (.spT (.lf 13707516 17630370) (.lf 16096900 20711417)) (.spT (.lf 13694104 17617634) (.lf 16081149 20695667))) (.lf 25577362 33029814)) (.spT (.spC (.spT (.lf 13687446 17572613) (.lf 16073332 20649149)) (.spT (.lf 13660661 17547179) (.lf 16041877 20617695))) (.lf 25539914 32949510))) (.spC (.spT (.spC (.spT (.lf 13660726 17529561) (.lf 16041954 20600091)) (.spT (.lf 13633993 17488480) (.lf 16010560 20553001))) (.lf 25490055 32876439)) (.spT (.spC (.spT (.lf 13620678 17467961) (.lf 15994925 20529489)) (.spT (.lf 13607325 17439600) (.lf 15979244 20498127))) (.lf 25465163 32809531))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13595298 17406175) (.lf 15965121 20461999)) (.spT (.lf 13582099 17378142) (.lf 15949621 20430999))) (.lf 25589745 32739990)) (.spT (.spC (.spT (.lf 13568842 17357394) (.lf 15934053 20407271)) (.spT (.lf 13555655 17329388) (.lf 15918568 20376301))) (.lf 25564767 32673278))) (.spC (.spT (.spC (.spT (.lf 13535789 17297621) (.lf 15895238 20340069)) (.spT (.lf 13522622 17269656) (.lf 15879776 20309144))) (.lf 25446518 32603561)) (.spT (.spC (.spT (.lf 13450265 17186455) (.lf 15867593 20285594)) (.spT (.lf 13499026 17158435) (.lf 15852067 20254542))) (.lf 25502396 32537044)))) (.spC (.spC (.spT (.spC (.spT (.lf 13427850 17124784) (.lf 15841150 20218759)) (.spT (.lf 13408238 17098454) (.lf 15818013 20187909))) (.lf 25465208 32467846)) (.spT (.spC (.spT (.lf 13456863 17073178) (.lf 15802555 20159615)) (.spT (.lf 13443747 17053083) (.lf 15787152 20136512))) (.lf 25427924 32398469))) (.spC (.spT (.spC (.spT (.lf 13369036 17023160) (.lf 15771765 20103583)) (.spT (.lf 13355993 16995391) (.lf 15756378 20072809))) (.lf 25403141 32332236)) (.spT (.spC (.spT (.lf 13349471 16968707) (.lf 15748685 20044622)) (.spT (.lf 13336447 16948661) (.lf 15733320 20021575))) (.lf 25365965 32303198)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B6_sub_64_p0 c4_B6_sub_64_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B6_sub_64_p2 c4_B6_sub_64_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B6_sub_64_p4 c4_B6_sub_64_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B6_sub_64_p6 c4_B6_sub_64_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) c4_B6_sub_64_p8 c4_B6_sub_64_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) c4_B6_sub_64_p10 c4_B6_sub_64_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) c4_B6_sub_64_p12 c4_B6_sub_64_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) c4_B6_sub_64_p14 c4_B6_sub_64_p15))))

private theorem c4_B6_sub_65_p0 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13316412 16916523) (.lf 15709684 19984821)) (.spT (.lf 13309910 16895009) (.lf 15702013 19961809))) (.lf 25327858 32242044)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p1 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13290416 16863074) (.lf 15679016 19925382)) (.spT (.lf 13283920 16841581) (.lf 15671353 19902392))) (.lf 25303124 32185961)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p2 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13216238 16811951) (.lf 15663689 19871265)) (.spT (.lf 13264445 16799630) (.lf 15648378 19855954))) (.lf 25278389 32159857)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p3 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13187343 16764525) (.lf 15629443 19817151)) (.spT (.lf 13174502 16744670) (.lf 15614225 19794323))) (.lf 25253728 32093910)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p4 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13161561 16718782) (.lf 15598887 19765440)) (.spT (.lf 13155147 16697462) (.lf 15591285 19742634))) (.lf 25308759 32037742)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p5 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13135905 16612438) (.lf 15568480 19713971)) (.spT (.lf 13129497 16644358) (.lf 15560885 19683593))) (.lf 25284068 31981894)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p6 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13116694 16561671) (.lf 15545711 19658668)) (.spT (.lf 13110299 16540442) (.lf 15538132 19635930))) (.lf 25234781 31910257)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p7 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13097508 16518819) (.lf 15522973 19611286)) (.spT (.lf 13084718 16491521) (.lf 15507813 19580968))) (.lf 25234781 31870454)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p8 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13072185 16466967) (.lf 15492960 19553455)) (.spT (.lf 13065799 16445769) (.lf 15485392 19530749))) (.lf 25198295 31802467)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p9 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13053046 16427811) (.lf 15470276 19509780)) (.spT (.lf 13046666 16399072) (.lf 15462715 19479535))) (.lf 25173700 31746836)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p10 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13033931 16381147) (.lf 15447622 19458603)) (.spT (.lf 13014811 16355446) (.lf 15424961 19428388))) (.lf 25149128 31691268)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p11 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13017802 16329169) (.lf 15428506 19402817)) (.spT (.lf 12998789 16311124) (.lf 15405972 19380282))) (.lf 25136854 31648639)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p12 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12986088 16296095) (.lf 15390920 19362255)) (.spT (.lf 12973431 16269081) (.lf 15375919 19332253))) (.lf 25179236 31669330)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p13 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12967091 16249608) (.lf 15368404 19311283)) (.spT (.lf 12900765 16228622) (.lf 15360911 19288803))) (.lf 25154659 31613838)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p14 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12888172 16143238) (.lf 15345917 19260377)) (.spT (.lf 12881886 16182217) (.lf 15338431 19237920))) (.lf 25130106 31558411)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_65_p15 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12869312 16164277) (.lf 15323460 19216998)) (.spT (.lf 12856750 16137343) (.lf 15308502 19187084))) (.lf 25105577 31503027)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_65 :
    evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13316412 16916523) (.lf 15709684 19984821)) (.spT (.lf 13309910 16895009) (.lf 15702013 19961809))) (.lf 25327858 32242044)) (.spT (.spC (.spT (.lf 13290416 16863074) (.lf 15679016 19925382)) (.spT (.lf 13283920 16841581) (.lf 15671353 19902392))) (.lf 25303124 32185961))) (.spC (.spT (.spC (.spT (.lf 13216238 16811951) (.lf 15663689 19871265)) (.spT (.lf 13264445 16799630) (.lf 15648378 19855954))) (.lf 25278389 32159857)) (.spT (.spC (.spT (.lf 13187343 16764525) (.lf 15629443 19817151)) (.spT (.lf 13174502 16744670) (.lf 15614225 19794323))) (.lf 25253728 32093910)))) (.spC (.spC (.spT (.spC (.spT (.lf 13161561 16718782) (.lf 15598887 19765440)) (.spT (.lf 13155147 16697462) (.lf 15591285 19742634))) (.lf 25308759 32037742)) (.spT (.spC (.spT (.lf 13135905 16612438) (.lf 15568480 19713971)) (.spT (.lf 13129497 16644358) (.lf 15560885 19683593))) (.lf 25284068 31981894))) (.spC (.spT (.spC (.spT (.lf 13116694 16561671) (.lf 15545711 19658668)) (.spT (.lf 13110299 16540442) (.lf 15538132 19635930))) (.lf 25234781 31910257)) (.spT (.spC (.spT (.lf 13097508 16518819) (.lf 15522973 19611286)) (.spT (.lf 13084718 16491521) (.lf 15507813 19580968))) (.lf 25234781 31870454))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13072185 16466967) (.lf 15492960 19553455)) (.spT (.lf 13065799 16445769) (.lf 15485392 19530749))) (.lf 25198295 31802467)) (.spT (.spC (.spT (.lf 13053046 16427811) (.lf 15470276 19509780)) (.spT (.lf 13046666 16399072) (.lf 15462715 19479535))) (.lf 25173700 31746836))) (.spC (.spT (.spC (.spT (.lf 13033931 16381147) (.lf 15447622 19458603)) (.spT (.lf 13014811 16355446) (.lf 15424961 19428388))) (.lf 25149128 31691268)) (.spT (.spC (.spT (.lf 13017802 16329169) (.lf 15428506 19402817)) (.spT (.lf 12998789 16311124) (.lf 15405972 19380282))) (.lf 25136854 31648639)))) (.spC (.spC (.spT (.spC (.spT (.lf 12986088 16296095) (.lf 15390920 19362255)) (.spT (.lf 12973431 16269081) (.lf 15375919 19332253))) (.lf 25179236 31669330)) (.spT (.spC (.spT (.lf 12967091 16249608) (.lf 15368404 19311283)) (.spT (.lf 12900765 16228622) (.lf 15360911 19288803))) (.lf 25154659 31613838))) (.spC (.spT (.spC (.spT (.lf 12888172 16143238) (.lf 15345917 19260377)) (.spT (.lf 12881886 16182217) (.lf 15338431 19237920))) (.lf 25130106 31558411)) (.spT (.spC (.spT (.lf 12869312 16164277) (.lf 15323460 19216998)) (.spT (.lf 12856750 16137343) (.lf 15308502 19187084))) (.lf 25105577 31503027)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B6_sub_65_p0 c4_B6_sub_65_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B6_sub_65_p2 c4_B6_sub_65_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B6_sub_65_p4 c4_B6_sub_65_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B6_sub_65_p6 c4_B6_sub_65_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) c4_B6_sub_65_p8 c4_B6_sub_65_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) c4_B6_sub_65_p10 c4_B6_sub_65_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) c4_B6_sub_65_p12 c4_B6_sub_65_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) c4_B6_sub_65_p14 c4_B6_sub_65_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13891924 17943291) (.lf 16238961 20988096)) (.spT (.lf 13878371 17914576) (.lf 16223118 20956410))) (.lf 25727572 33341709)) (.spT (.spC (.spT (.lf 13808244 17821720) (.lf 16215185 20925408)) (.spT (.lf 13781301 17796137) (.lf 16183546 20893769))) (.lf 25689903 33260933))) (.spC (.spT (.spC (.spT (.lf 13774605 17771568) (.lf 16175682 20867695)) (.spT (.lf 13761153 17727202) (.lf 16159886 20820305))) (.lf 25652345 33190611)) (.spT (.spC (.spT (.lf 13741005 17700850) (.lf 16136226 20789425)) (.spT (.lf 13727573 17672323) (.lf 16120452 20757878))) (.lf 25614786 33110072)))) (.spC (.spC (.spT (.spC (.spT (.lf 13707516 17630370) (.lf 16096900 20711417)) (.spT (.lf 13694104 17617634) (.lf 16081149 20695667))) (.lf 25577362 33029814)) (.spT (.spC (.spT (.lf 13687446 17572613) (.lf 16073332 20649149)) (.spT (.lf 13660661 17547179) (.lf 16041877 20617695))) (.lf 25539914 32949510))) (.spC (.spT (.spC (.spT (.lf 13660726 17529561) (.lf 16041954 20600091)) (.spT (.lf 13633993 17488480) (.lf 16010560 20553001))) (.lf 25490055 32876439)) (.spT (.spC (.spT (.lf 13620678 17467961) (.lf 15994925 20529489)) (.spT (.lf 13607325 17439600) (.lf 15979244 20498127))) (.lf 25465163 32809531))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13595298 17406175) (.lf 15965121 20461999)) (.spT (.lf 13582099 17378142) (.lf 15949621 20430999))) (.lf 25589745 32739990)) (.spT (.spC (.spT (.lf 13568842 17357394) (.lf 15934053 20407271)) (.spT (.lf 13555655 17329388) (.lf 15918568 20376301))) (.lf 25564767 32673278))) (.spC (.spT (.spC (.spT (.lf 13535789 17297621) (.lf 15895238 20340069)) (.spT (.lf 13522622 17269656) (.lf 15879776 20309144))) (.lf 25446518 32603561)) (.spT (.spC (.spT (.lf 13450265 17186455) (.lf 15867593 20285594)) (.spT (.lf 13499026 17158435) (.lf 15852067 20254542))) (.lf 25502396 32537044)))) (.spC (.spC (.spT (.spC (.spT (.lf 13427850 17124784) (.lf 15841150 20218759)) (.spT (.lf 13408238 17098454) (.lf 15818013 20187909))) (.lf 25465208 32467846)) (.spT (.spC (.spT (.lf 13456863 17073178) (.lf 15802555 20159615)) (.spT (.lf 13443747 17053083) (.lf 15787152 20136512))) (.lf 25427924 32398469))) (.spC (.spT (.spC (.spT (.lf 13369036 17023160) (.lf 15771765 20103583)) (.spT (.lf 13355993 16995391) (.lf 15756378 20072809))) (.lf 25403141 32332236)) (.spT (.spC (.spT (.lf 13349471 16968707) (.lf 15748685 20044622)) (.spT (.lf 13336447 16948661) (.lf 15733320 20021575))) (.lf 25365965 32303198)))))) = true) ∧
    (evalC4Tree fn4_B6_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13316412 16916523) (.lf 15709684 19984821)) (.spT (.lf 13309910 16895009) (.lf 15702013 19961809))) (.lf 25327858 32242044)) (.spT (.spC (.spT (.lf 13290416 16863074) (.lf 15679016 19925382)) (.spT (.lf 13283920 16841581) (.lf 15671353 19902392))) (.lf 25303124 32185961))) (.spC (.spT (.spC (.spT (.lf 13216238 16811951) (.lf 15663689 19871265)) (.spT (.lf 13264445 16799630) (.lf 15648378 19855954))) (.lf 25278389 32159857)) (.spT (.spC (.spT (.lf 13187343 16764525) (.lf 15629443 19817151)) (.spT (.lf 13174502 16744670) (.lf 15614225 19794323))) (.lf 25253728 32093910)))) (.spC (.spC (.spT (.spC (.spT (.lf 13161561 16718782) (.lf 15598887 19765440)) (.spT (.lf 13155147 16697462) (.lf 15591285 19742634))) (.lf 25308759 32037742)) (.spT (.spC (.spT (.lf 13135905 16612438) (.lf 15568480 19713971)) (.spT (.lf 13129497 16644358) (.lf 15560885 19683593))) (.lf 25284068 31981894))) (.spC (.spT (.spC (.spT (.lf 13116694 16561671) (.lf 15545711 19658668)) (.spT (.lf 13110299 16540442) (.lf 15538132 19635930))) (.lf 25234781 31910257)) (.spT (.spC (.spT (.lf 13097508 16518819) (.lf 15522973 19611286)) (.spT (.lf 13084718 16491521) (.lf 15507813 19580968))) (.lf 25234781 31870454))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13072185 16466967) (.lf 15492960 19553455)) (.spT (.lf 13065799 16445769) (.lf 15485392 19530749))) (.lf 25198295 31802467)) (.spT (.spC (.spT (.lf 13053046 16427811) (.lf 15470276 19509780)) (.spT (.lf 13046666 16399072) (.lf 15462715 19479535))) (.lf 25173700 31746836))) (.spC (.spT (.spC (.spT (.lf 13033931 16381147) (.lf 15447622 19458603)) (.spT (.lf 13014811 16355446) (.lf 15424961 19428388))) (.lf 25149128 31691268)) (.spT (.spC (.spT (.lf 13017802 16329169) (.lf 15428506 19402817)) (.spT (.lf 12998789 16311124) (.lf 15405972 19380282))) (.lf 25136854 31648639)))) (.spC (.spC (.spT (.spC (.spT (.lf 12986088 16296095) (.lf 15390920 19362255)) (.spT (.lf 12973431 16269081) (.lf 15375919 19332253))) (.lf 25179236 31669330)) (.spT (.spC (.spT (.lf 12967091 16249608) (.lf 15368404 19311283)) (.spT (.lf 12900765 16228622) (.lf 15360911 19288803))) (.lf 25154659 31613838))) (.spC (.spT (.spC (.spT (.lf 12888172 16143238) (.lf 15345917 19260377)) (.spT (.lf 12881886 16182217) (.lf 15338431 19237920))) (.lf 25130106 31558411)) (.spT (.spC (.spT (.lf 12869312 16164277) (.lf 15323460 19216998)) (.spT (.lf 12856750 16137343) (.lf 15308502 19187084))) (.lf 25105577 31503027)))))) = true) :=
  ⟨c4_B6_sub_64, c4_B6_sub_65⟩
