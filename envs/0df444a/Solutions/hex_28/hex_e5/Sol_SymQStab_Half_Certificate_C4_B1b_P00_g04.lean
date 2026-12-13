-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P00_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:42:25.356377+00:00
-- url     : https://prove2.me/submissions/a9b83687-e681-4426-a494-12c0111289cc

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_15_p0 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 17423478 19546046) (.spT (.lf 16324122 16324122) (.lf 17389448 19495001))) (.lf 21444281 24069449)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p1 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩ ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16224085 16224085) (.lf 17304670 19394561)) (.spT (.lf 16125599 16125599) (.lf 17203473 19284931))) (.lf 21256539 23860847)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p2 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16028627 16028627) (.lf 17120432 19188548)) (.spT (.lf 15933134 15933134) (.lf 17037080 19088526))) (.lf 21111245 23674156)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p3 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15839087 15839087) (.lf 16946049 18989730)) (.spT (.lf 15746453 15746453) (.lf 16855163 18890582))) (.lf 20926778 23469193)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p4 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15655199 15655199) (.lf 16782723 18793630)) (.spT (.lf 15565296 15565296) (.lf 16700936 18695486))) (.lf 20765143 23286933)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p5 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩ ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15476713 15476713) (.lf 16611842 18602001)) (.spT (.lf 15389422 15389422) (.lf 16538947 18521007))) (.lf 20613647 23095037)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p6 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15303393 15303393) (.lf 16458541 18424687)) (.spT (.lf 15218600 15218600) (.lf 16370097 18336243))) (.lf 20463324 22924692)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p7 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15135016 15135016) (.lf 16306216 18248100)) (.spT (.lf 15052616 15052616) (.lf 16227213 18161196))) (.lf 20304077 22745538)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p8 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14971373 14971373) (.lf 16165184 18082836)) (.spT (.lf 14891265 14891265) (.lf 16086713 17988670))) (.lf 20167552 22589270)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p9 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14812267 14812267) (.lf 16016088 17907990)) (.spT (.lf 14734356 14734356) (.lf 15938189 17814511))) (.lf 20020416 22412706)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p10 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14657510 14657510) (.lf 15860424 17736149)) (.spT (.lf 14581707 14581707) (.lf 15798530 17658781))) (.lf 25392465 25392465)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p11 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14506925 14506925) (.lf 15729290 17588800)) (.spT (.lf 14433145 14433145) (.lf 15652412 17511922))) (.lf 25255158 25255158)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p12 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14360346 14360346) (.lf 15597589 17431594)) (.spT (.lf 14288508 14288508) (.lf 15537075 17355951))) (.lf 25121792 25121792)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p13 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14217614 14217614) (.lf 15468853 17271820)) (.spT (.lf 14147643 14147643) (.lf 15393688 17196655))) (.lf 24992211 24992211)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p14 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14078578 14078578) (.lf 15341166 17128528)) (.spT (.lf 14010402 14010402) (.lf 15273979 17061341))) (.lf 24866264 24866264)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_15_p15 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13943097 13943097) (.lf 15214431 16985841)) (.spT (.lf 13876647 13876647) (.lf 15169901 16926467))) (.lf 24743809 24743809)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_15 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 17423478 19546046) (.spT (.lf 16324122 16324122) (.lf 17389448 19495001))) (.lf 21444281 24069449)) (.spT (.spC (.spT (.lf 16224085 16224085) (.lf 17304670 19394561)) (.spT (.lf 16125599 16125599) (.lf 17203473 19284931))) (.lf 21256539 23860847))) (.spC (.spT (.spC (.spT (.lf 16028627 16028627) (.lf 17120432 19188548)) (.spT (.lf 15933134 15933134) (.lf 17037080 19088526))) (.lf 21111245 23674156)) (.spT (.spC (.spT (.lf 15839087 15839087) (.lf 16946049 18989730)) (.spT (.lf 15746453 15746453) (.lf 16855163 18890582))) (.lf 20926778 23469193)))) (.spC (.spC (.spT (.spC (.spT (.lf 15655199 15655199) (.lf 16782723 18793630)) (.spT (.lf 15565296 15565296) (.lf 16700936 18695486))) (.lf 20765143 23286933)) (.spT (.spC (.spT (.lf 15476713 15476713) (.lf 16611842 18602001)) (.spT (.lf 15389422 15389422) (.lf 16538947 18521007))) (.lf 20613647 23095037))) (.spC (.spT (.spC (.spT (.lf 15303393 15303393) (.lf 16458541 18424687)) (.spT (.lf 15218600 15218600) (.lf 16370097 18336243))) (.lf 20463324 22924692)) (.spT (.spC (.spT (.lf 15135016 15135016) (.lf 16306216 18248100)) (.spT (.lf 15052616 15052616) (.lf 16227213 18161196))) (.lf 20304077 22745538))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14971373 14971373) (.lf 16165184 18082836)) (.spT (.lf 14891265 14891265) (.lf 16086713 17988670))) (.lf 20167552 22589270)) (.spT (.spC (.spT (.lf 14812267 14812267) (.lf 16016088 17907990)) (.spT (.lf 14734356 14734356) (.lf 15938189 17814511))) (.lf 20020416 22412706))) (.spC (.spT (.spC (.spT (.lf 14657510 14657510) (.lf 15860424 17736149)) (.spT (.lf 14581707 14581707) (.lf 15798530 17658781))) (.lf 25392465 25392465)) (.spT (.spC (.spT (.lf 14506925 14506925) (.lf 15729290 17588800)) (.spT (.lf 14433145 14433145) (.lf 15652412 17511922))) (.lf 25255158 25255158)))) (.spC (.spC (.spT (.spC (.spT (.lf 14360346 14360346) (.lf 15597589 17431594)) (.spT (.lf 14288508 14288508) (.lf 15537075 17355951))) (.lf 25121792 25121792)) (.spT (.spC (.spT (.lf 14217614 14217614) (.lf 15468853 17271820)) (.spT (.lf 14147643 14147643) (.lf 15393688 17196655))) (.lf 24992211 24992211))) (.spC (.spT (.spC (.spT (.lf 14078578 14078578) (.lf 15341166 17128528)) (.spT (.lf 14010402 14010402) (.lf 15273979 17061341))) (.lf 24866264 24866264)) (.spT (.spC (.spT (.lf 13943097 13943097) (.lf 15214431 16985841)) (.spT (.lf 13876647 13876647) (.lf 15169901 16926467))) (.lf 24743809 24743809)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208295057528555051634881724416, 0, true⟩) (by decide +kernel) c4_B1b_sub_15_p0 c4_B1b_sub_15_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208314400341668885701677023232, 0, true⟩) (by decide +kernel) c4_B1b_sub_15_p2 c4_B1b_sub_15_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208333743154782719768472322048, 0, true⟩) (by decide +kernel) c4_B1b_sub_15_p4 c4_B1b_sub_15_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208353085967896553835267620864, 0, true⟩) (by decide +kernel) c4_B1b_sub_15_p6 c4_B1b_sub_15_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩) (by decide +kernel) c4_B1b_sub_15_p8 c4_B1b_sub_15_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩) (by decide +kernel) c4_B1b_sub_15_p10 c4_B1b_sub_15_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩) (by decide +kernel) c4_B1b_sub_15_p12 c4_B1b_sub_15_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩) (by decide +kernel) c4_B1b_sub_15_p14 c4_B1b_sub_15_p15))))

private theorem c4_B1b_sub_16_p0 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13811036 13811036) (.lf 15089977 16846813)) (.spT (.lf 13746247 13746247) (.lf 15045725 16787810))) (.lf 24624714 24624714)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p1 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13682266 13682266) (.lf 14971241 16713185)) (.spT (.lf 13619077 13619077) (.lf 14912874 16647522))) (.lf 24508849 24508849)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p2 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13556665 13556665) (.lf 14854803 16580590)) (.spT (.lf 13495017 13495017) (.lf 14803980 16515246))) (.lf 24396094 24396094)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p3 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13434118 13434118) (.lf 14752002 16447696)) (.spT (.lf 13373954 13373954) (.lf 14694545 16390239))) (.lf 24286334 24286334)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p4 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13314513 13314513) (.lf 14637750 16324811)) (.spT (.lf 13255782 13255782) (.lf 14587743 16267660))) (.lf 24179459 24179459)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p5 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13197747 13197747) (.lf 14530010 16208490)) (.spT (.lf 13140397 13140397) (.lf 14487483 16144700))) (.lf 24075365 24075365)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p6 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13083719 13083719) (.lf 14437032 16081121)) (.spT (.lf 13027701 13027701) (.lf 14380802 16024891))) (.lf 23973952 23973952)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p7 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12972333 12972333) (.lf 14331772 15972263)) (.spT (.lf 12917602 12917602) (.lf 14282811 15916307))) (.lf 23875125 23875125)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p8 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12863499 12863499) (.lf 14224964 15854852)) (.spT (.lf 12810011 12810011) (.lf 14183411 15799448))) (.lf 23778794 23778794)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p9 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12757129 12757129) (.lf 14128142 15745401)) (.spT (.lf 12704842 12704842) (.lf 14086791 15690267))) (.lf 23684874 23684874)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p10 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12653141 12653141) (.lf 14038582 15637534)) (.spT (.lf 12602016 12602016) (.lf 13990575 15582669))) (.lf 23593281 23593281)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p11 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12551456 12551456) (.lf 13942936 15531306)) (.spT (.lf 12501453 12501453) (.lf 13902007 15476735))) (.lf 23503937 23503937)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p12 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12451998 12451998) (.lf 13851860 15427334)) (.spT (.lf 12403081 12403081) (.lf 13811317 15373278))) (.lf 23416767 23416767)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p13 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12354694 12354694) (.lf 13770907 15324461)) (.spT (.lf 12306828 12306828) (.lf 13723839 15270668))) (.lf 23331699 23331699)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p14 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12259475 12259475) (.lf 13677357 15223859)) (.spT (.lf 12212627 12212627) (.lf 13637208 15170327))) (.lf 23248664 23248664)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_16_p15 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12166276 12166276) (.lf 13594666 15128358)) (.spT (.lf 12120413 12120413) (.lf 13554877 15075306))) (.lf 23167597 23167597)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_16 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13811036 13811036) (.lf 15089977 16846813)) (.spT (.lf 13746247 13746247) (.lf 15045725 16787810))) (.lf 24624714 24624714)) (.spT (.spC (.spT (.lf 13682266 13682266) (.lf 14971241 16713185)) (.spT (.lf 13619077 13619077) (.lf 14912874 16647522))) (.lf 24508849 24508849))) (.spC (.spT (.spC (.spT (.lf 13556665 13556665) (.lf 14854803 16580590)) (.spT (.lf 13495017 13495017) (.lf 14803980 16515246))) (.lf 24396094 24396094)) (.spT (.spC (.spT (.lf 13434118 13434118) (.lf 14752002 16447696)) (.spT (.lf 13373954 13373954) (.lf 14694545 16390239))) (.lf 24286334 24286334)))) (.spC (.spC (.spT (.spC (.spT (.lf 13314513 13314513) (.lf 14637750 16324811)) (.spT (.lf 13255782 13255782) (.lf 14587743 16267660))) (.lf 24179459 24179459)) (.spT (.spC (.spT (.lf 13197747 13197747) (.lf 14530010 16208490)) (.spT (.lf 13140397 13140397) (.lf 14487483 16144700))) (.lf 24075365 24075365))) (.spC (.spT (.spC (.spT (.lf 13083719 13083719) (.lf 14437032 16081121)) (.spT (.lf 13027701 13027701) (.lf 14380802 16024891))) (.lf 23973952 23973952)) (.spT (.spC (.spT (.lf 12972333 12972333) (.lf 14331772 15972263)) (.spT (.lf 12917602 12917602) (.lf 14282811 15916307))) (.lf 23875125 23875125))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12863499 12863499) (.lf 14224964 15854852)) (.spT (.lf 12810011 12810011) (.lf 14183411 15799448))) (.lf 23778794 23778794)) (.spT (.spC (.spT (.lf 12757129 12757129) (.lf 14128142 15745401)) (.spT (.lf 12704842 12704842) (.lf 14086791 15690267))) (.lf 23684874 23684874))) (.spC (.spT (.spC (.spT (.lf 12653141 12653141) (.lf 14038582 15637534)) (.spT (.lf 12602016 12602016) (.lf 13990575 15582669))) (.lf 23593281 23593281)) (.spT (.spC (.spT (.lf 12551456 12551456) (.lf 13942936 15531306)) (.spT (.lf 12501453 12501453) (.lf 13902007 15476735))) (.lf 23503937 23503937)))) (.spC (.spC (.spT (.spC (.spT (.lf 12451998 12451998) (.lf 13851860 15427334)) (.spT (.lf 12403081 12403081) (.lf 13811317 15373278))) (.lf 23416767 23416767)) (.spT (.spC (.spT (.lf 12354694 12354694) (.lf 13770907 15324461)) (.spT (.lf 12306828 12306828) (.lf 13723839 15270668))) (.lf 23331699 23331699))) (.spC (.spT (.spC (.spT (.lf 12259475 12259475) (.lf 13677357 15223859)) (.spT (.lf 12212627 12212627) (.lf 13637208 15170327))) (.lf 23248664 23248664)) (.spT (.spC (.spT (.lf 12166276 12166276) (.lf 13594666 15128358)) (.spT (.lf 12120413 12120413) (.lf 13554877 15075306))) (.lf 23167597 23167597)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩) (by decide +kernel) c4_B1b_sub_16_p0 c4_B1b_sub_16_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩) (by decide +kernel) c4_B1b_sub_16_p2 c4_B1b_sub_16_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩) (by decide +kernel) c4_B1b_sub_16_p4 c4_B1b_sub_16_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩) (by decide +kernel) c4_B1b_sub_16_p6 c4_B1b_sub_16_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩) (by decide +kernel) c4_B1b_sub_16_p8 c4_B1b_sub_16_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩) (by decide +kernel) c4_B1b_sub_16_p10 c4_B1b_sub_16_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩) (by decide +kernel) c4_B1b_sub_16_p12 c4_B1b_sub_16_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩) (by decide +kernel) c4_B1b_sub_16_p14 c4_B1b_sub_16_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 17423478 19546046) (.spT (.lf 16324122 16324122) (.lf 17389448 19495001))) (.lf 21444281 24069449)) (.spT (.spC (.spT (.lf 16224085 16224085) (.lf 17304670 19394561)) (.spT (.lf 16125599 16125599) (.lf 17203473 19284931))) (.lf 21256539 23860847))) (.spC (.spT (.spC (.spT (.lf 16028627 16028627) (.lf 17120432 19188548)) (.spT (.lf 15933134 15933134) (.lf 17037080 19088526))) (.lf 21111245 23674156)) (.spT (.spC (.spT (.lf 15839087 15839087) (.lf 16946049 18989730)) (.spT (.lf 15746453 15746453) (.lf 16855163 18890582))) (.lf 20926778 23469193)))) (.spC (.spC (.spT (.spC (.spT (.lf 15655199 15655199) (.lf 16782723 18793630)) (.spT (.lf 15565296 15565296) (.lf 16700936 18695486))) (.lf 20765143 23286933)) (.spT (.spC (.spT (.lf 15476713 15476713) (.lf 16611842 18602001)) (.spT (.lf 15389422 15389422) (.lf 16538947 18521007))) (.lf 20613647 23095037))) (.spC (.spT (.spC (.spT (.lf 15303393 15303393) (.lf 16458541 18424687)) (.spT (.lf 15218600 15218600) (.lf 16370097 18336243))) (.lf 20463324 22924692)) (.spT (.spC (.spT (.lf 15135016 15135016) (.lf 16306216 18248100)) (.spT (.lf 15052616 15052616) (.lf 16227213 18161196))) (.lf 20304077 22745538))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14971373 14971373) (.lf 16165184 18082836)) (.spT (.lf 14891265 14891265) (.lf 16086713 17988670))) (.lf 20167552 22589270)) (.spT (.spC (.spT (.lf 14812267 14812267) (.lf 16016088 17907990)) (.spT (.lf 14734356 14734356) (.lf 15938189 17814511))) (.lf 20020416 22412706))) (.spC (.spT (.spC (.spT (.lf 14657510 14657510) (.lf 15860424 17736149)) (.spT (.lf 14581707 14581707) (.lf 15798530 17658781))) (.lf 25392465 25392465)) (.spT (.spC (.spT (.lf 14506925 14506925) (.lf 15729290 17588800)) (.spT (.lf 14433145 14433145) (.lf 15652412 17511922))) (.lf 25255158 25255158)))) (.spC (.spC (.spT (.spC (.spT (.lf 14360346 14360346) (.lf 15597589 17431594)) (.spT (.lf 14288508 14288508) (.lf 15537075 17355951))) (.lf 25121792 25121792)) (.spT (.spC (.spT (.lf 14217614 14217614) (.lf 15468853 17271820)) (.spT (.lf 14147643 14147643) (.lf 15393688 17196655))) (.lf 24992211 24992211))) (.spC (.spT (.spC (.spT (.lf 14078578 14078578) (.lf 15341166 17128528)) (.spT (.lf 14010402 14010402) (.lf 15273979 17061341))) (.lf 24866264 24866264)) (.spT (.spC (.spT (.lf 13943097 13943097) (.lf 15214431 16985841)) (.spT (.lf 13876647 13876647) (.lf 15169901 16926467))) (.lf 24743809 24743809)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13811036 13811036) (.lf 15089977 16846813)) (.spT (.lf 13746247 13746247) (.lf 15045725 16787810))) (.lf 24624714 24624714)) (.spT (.spC (.spT (.lf 13682266 13682266) (.lf 14971241 16713185)) (.spT (.lf 13619077 13619077) (.lf 14912874 16647522))) (.lf 24508849 24508849))) (.spC (.spT (.spC (.spT (.lf 13556665 13556665) (.lf 14854803 16580590)) (.spT (.lf 13495017 13495017) (.lf 14803980 16515246))) (.lf 24396094 24396094)) (.spT (.spC (.spT (.lf 13434118 13434118) (.lf 14752002 16447696)) (.spT (.lf 13373954 13373954) (.lf 14694545 16390239))) (.lf 24286334 24286334)))) (.spC (.spC (.spT (.spC (.spT (.lf 13314513 13314513) (.lf 14637750 16324811)) (.spT (.lf 13255782 13255782) (.lf 14587743 16267660))) (.lf 24179459 24179459)) (.spT (.spC (.spT (.lf 13197747 13197747) (.lf 14530010 16208490)) (.spT (.lf 13140397 13140397) (.lf 14487483 16144700))) (.lf 24075365 24075365))) (.spC (.spT (.spC (.spT (.lf 13083719 13083719) (.lf 14437032 16081121)) (.spT (.lf 13027701 13027701) (.lf 14380802 16024891))) (.lf 23973952 23973952)) (.spT (.spC (.spT (.lf 12972333 12972333) (.lf 14331772 15972263)) (.spT (.lf 12917602 12917602) (.lf 14282811 15916307))) (.lf 23875125 23875125))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12863499 12863499) (.lf 14224964 15854852)) (.spT (.lf 12810011 12810011) (.lf 14183411 15799448))) (.lf 23778794 23778794)) (.spT (.spC (.spT (.lf 12757129 12757129) (.lf 14128142 15745401)) (.spT (.lf 12704842 12704842) (.lf 14086791 15690267))) (.lf 23684874 23684874))) (.spC (.spT (.spC (.spT (.lf 12653141 12653141) (.lf 14038582 15637534)) (.spT (.lf 12602016 12602016) (.lf 13990575 15582669))) (.lf 23593281 23593281)) (.spT (.spC (.spT (.lf 12551456 12551456) (.lf 13942936 15531306)) (.spT (.lf 12501453 12501453) (.lf 13902007 15476735))) (.lf 23503937 23503937)))) (.spC (.spC (.spT (.spC (.spT (.lf 12451998 12451998) (.lf 13851860 15427334)) (.spT (.lf 12403081 12403081) (.lf 13811317 15373278))) (.lf 23416767 23416767)) (.spT (.spC (.spT (.lf 12354694 12354694) (.lf 13770907 15324461)) (.spT (.lf 12306828 12306828) (.lf 13723839 15270668))) (.lf 23331699 23331699))) (.spC (.spT (.spC (.spT (.lf 12259475 12259475) (.lf 13677357 15223859)) (.spT (.lf 12212627 12212627) (.lf 13637208 15170327))) (.lf 23248664 23248664)) (.spT (.spC (.spT (.lf 12166276 12166276) (.lf 13594666 15128358)) (.spT (.lf 12120413 12120413) (.lf 13554877 15075306))) (.lf 23167597 23167597)))))) = true) :=
  ⟨c4_B1b_sub_15, c4_B1b_sub_16⟩
