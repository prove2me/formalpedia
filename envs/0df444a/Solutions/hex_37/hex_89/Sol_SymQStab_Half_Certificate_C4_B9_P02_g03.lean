-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:31:35.291282+00:00
-- url     : https://prove2.me/submissions/aa4b8ac5-559c-48bb-84d3-ddabcd6332d4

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

private theorem c4_B9_sub_71_p0 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 14913336 20235098) (.lf 17197361 23325248)) (.spT (.lf 14913336 20201575) (.lf 17197361 23291725))) (.lf 21752190 29493337)) (.spT (.spT (.lf 14903234 20169738) (.lf 17147092 23317837)) (.lf 21730968 29429672))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p1 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14869687 20100716) (.lf 17147027 23181822)) (.spT (.lf 14840702 20039872) (.lf 17113602 23114972))) (.lf 21688525 29334174)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p2 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14792845 19949208) (.lf 17096922 23054703)) (.spT (.lf 14797279 19896837) (.lf 17063529 22996267))) (.lf 21667386 29207093)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p3 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14749563 19832824) (.lf 17046898 22929233)) (.spT (.lf 14720727 19772223) (.lf 17013571 22862578))) (.lf 21625108 29080259)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p4 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14672141 19690002) (.lf 16995783 22810322)) (.spT (.lf 14643568 19629883) (.lf 16962685 22744126))) (.lf 21583139 28964889)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p5 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14627493 19571158) (.lf 16944064 22681982)) (.spT (.lf 14613291 19524827) (.lf 16927613 22632631))) (.lf 26194536 35081747)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p6 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14598951 19484121) (.lf 16911002 22588876)) (.spT (.lf 14570604 19424476) (.lf 16878165 22523202))) (.lf 26227487 34964445)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p7 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14549281 19371824) (.lf 16853465 22466015)) (.spT (.lf 14535128 19317454) (.lf 16837071 22408635))) (.lf 26189105 34839869)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p8 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14513991 19268064) (.lf 16812586 22354750)) (.spT (.lf 14499858 19221958) (.lf 16796216 22305638))) (.lf 26151021 34726980)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p9 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14420152 19136684) (.lf 16779813 22250126)) (.spT (.lf 14424752 19110044) (.lf 16747104 22184708))) (.lf 26125482 34626628)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p10 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14378015 19039089) (.lf 16730781 22143433)) (.spT (.lf 14363974 19017581) (.lf 16714443 22086248))) (.lf 26100019 34516042)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p11 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14349964 18941570) (.lf 16698140 22039857)) (.spT (.lf 14328933 18897166) (.lf 16673668 21990913))) (.lf 26061824 34402517)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p12 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14314947 18844887) (.lf 16657393 21935614)) (.spT (.lf 14268438 18766512) (.lf 16641094 21886717))) (.lf 26036385 34302506)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p13 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14247547 18718932) (.lf 16616729 21834569)) (.spT (.lf 14233593 18673159) (.lf 16600454 21785744))) (.lf 25998265 34199629)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p14 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14187315 18635038) (.lf 16584259 21744586)) (.spT (.lf 14173406 18581179) (.lf 16568000 21687679))) (.lf 25972900 34089453)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_71_p15 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14162454 18546934) (.lf 16555197 21651033)) (.spT (.lf 14148690 18501685) (.lf 16539108 21602768))) (.lf 25960218 34003199)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_71 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14913336 20235098) (.lf 17197361 23325248)) (.spT (.lf 14913336 20201575) (.lf 17197361 23291725))) (.lf 21752190 29493337)) (.spT (.spT (.lf 14903234 20169738) (.lf 17147092 23317837)) (.lf 21730968 29429672))) (.spT (.spC (.spT (.lf 14869687 20100716) (.lf 17147027 23181822)) (.spT (.lf 14840702 20039872) (.lf 17113602 23114972))) (.lf 21688525 29334174))) (.spC (.spT (.spC (.spT (.lf 14792845 19949208) (.lf 17096922 23054703)) (.spT (.lf 14797279 19896837) (.lf 17063529 22996267))) (.lf 21667386 29207093)) (.spT (.spC (.spT (.lf 14749563 19832824) (.lf 17046898 22929233)) (.spT (.lf 14720727 19772223) (.lf 17013571 22862578))) (.lf 21625108 29080259)))) (.spC (.spC (.spT (.spC (.spT (.lf 14672141 19690002) (.lf 16995783 22810322)) (.spT (.lf 14643568 19629883) (.lf 16962685 22744126))) (.lf 21583139 28964889)) (.spT (.spC (.spT (.lf 14627493 19571158) (.lf 16944064 22681982)) (.spT (.lf 14613291 19524827) (.lf 16927613 22632631))) (.lf 26194536 35081747))) (.spC (.spT (.spC (.spT (.lf 14598951 19484121) (.lf 16911002 22588876)) (.spT (.lf 14570604 19424476) (.lf 16878165 22523202))) (.lf 26227487 34964445)) (.spT (.spC (.spT (.lf 14549281 19371824) (.lf 16853465 22466015)) (.spT (.lf 14535128 19317454) (.lf 16837071 22408635))) (.lf 26189105 34839869))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14513991 19268064) (.lf 16812586 22354750)) (.spT (.lf 14499858 19221958) (.lf 16796216 22305638))) (.lf 26151021 34726980)) (.spT (.spC (.spT (.lf 14420152 19136684) (.lf 16779813 22250126)) (.spT (.lf 14424752 19110044) (.lf 16747104 22184708))) (.lf 26125482 34626628))) (.spC (.spT (.spC (.spT (.lf 14378015 19039089) (.lf 16730781 22143433)) (.spT (.lf 14363974 19017581) (.lf 16714443 22086248))) (.lf 26100019 34516042)) (.spT (.spC (.spT (.lf 14349964 18941570) (.lf 16698140 22039857)) (.spT (.lf 14328933 18897166) (.lf 16673668 21990913))) (.lf 26061824 34402517)))) (.spC (.spC (.spT (.spC (.spT (.lf 14314947 18844887) (.lf 16657393 21935614)) (.spT (.lf 14268438 18766512) (.lf 16641094 21886717))) (.lf 26036385 34302506)) (.spT (.spC (.spT (.lf 14247547 18718932) (.lf 16616729 21834569)) (.spT (.lf 14233593 18673159) (.lf 16600454 21785744))) (.lf 25998265 34199629))) (.spC (.spT (.spC (.spT (.lf 14187315 18635038) (.lf 16584259 21744586)) (.spT (.lf 14173406 18581179) (.lf 16568000 21687679))) (.lf 25972900 34089453)) (.spT (.spC (.spT (.lf 14162454 18546934) (.lf 16555197 21651033)) (.spT (.lf 14148690 18501685) (.lf 16539108 21602768))) (.lf 25960218 34003199)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B9_sub_71_p0 c4_B9_sub_71_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B9_sub_71_p2 c4_B9_sub_71_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B9_sub_71_p4 c4_B9_sub_71_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B9_sub_71_p6 c4_B9_sub_71_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B9_sub_71_p8 c4_B9_sub_71_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B9_sub_71_p10 c4_B9_sub_71_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B9_sub_71_p12 c4_B9_sub_71_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B9_sub_71_p14 c4_B9_sub_71_p15))))

private theorem c4_B9_sub_72_p0 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14135133 18458570) (.lf 16523261 21556682)) (.spT (.lf 14121383 18421401) (.lf 16507188 21516499))) (.lf 26101596 34071300)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p1 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14100708 18373693) (.lf 16483019 21464259)) (.spT (.lf 14086978 18328553) (.lf 16466969 21416110))) (.lf 26063380 33968579)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p2 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14080106 18292580) (.lf 16458937 21378631)) (.spT (.lf 14066383 18247462) (.lf 16442895 21330505))) (.lf 26050666 33892893)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p3 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14045801 18204172) (.lf 16418836 21282704)) (.spT (.lf 13981665 18107968) (.lf 16418836 21250636))) (.lf 26037952 33806892)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p4 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13968014 18066174) (.lf 16402806 21205774)) (.spT (.lf 13954374 18021185) (.lf 16386788 21157719))) (.lf 26012531 33717735)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p5 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13941638 17985993) (.lf 16371832 21119664)) (.spT (.lf 13928142 17941480) (.lf 16355983 21072118))) (.lf 25999829 33642174)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p6 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13914593 17912303) (.lf 16340073 21039895)) (.spT (.lf 13907848 17866296) (.lf 16332152 20992372))) (.lf 26152651 33556287)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p7 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13887578 17849033) (.lf 16308348 20970553)) (.spT (.lf 13874094 17804564) (.lf 16292515 20923053))) (.lf 26139887 33480836)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p8 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13867346 17768788) (.lf 16284590 20885761)) (.spT (.lf 13860608 17722826) (.lf 16276677 20838284))) (.lf 26127173 33405785)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p9 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13847109 17688252) (.lf 16260825 20800676)) (.spT (.lf 13776886 17594642) (.lf 16252916 20769040))) (.lf 26114422 33330408)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p10 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13766326 17553973) (.lf 16240459 20725938)) (.spT (.lf 13752856 17525295) (.lf 16224568 20694156))) (.lf 26101665 33265278)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p11 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13750053 17485367) (.lf 16221261 20653582)) (.spT (.lf 13736651 17448930) (.lf 16205450 20614057))) (.lf 26101665 33193003)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p12 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13729977 17415519) (.lf 16197576 20579109)) (.spT (.lf 13723279 17385458) (.lf 16189675 20547504))) (.lf 26088982 33128239)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p13 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13709884 17350328) (.lf 16173872 20509287)) (.spT (.lf 13703186 17312365) (.lf 16165971 20469781))) (.lf 26088982 33066319)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p14 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13696499 17284933) (.lf 16158081 20440808)) (.spT (.lf 13683110 17256428) (.lf 16142287 20409219))) (.lf 26117509 33042642)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_72_p15 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13611895 17220079) (.lf 16132616 20370981)) (.spT (.lf 13605249 17190109) (.lf 16124739 20339472))) (.lf 26117509 32980752)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_72 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14135133 18458570) (.lf 16523261 21556682)) (.spT (.lf 14121383 18421401) (.lf 16507188 21516499))) (.lf 26101596 34071300)) (.spT (.spC (.spT (.lf 14100708 18373693) (.lf 16483019 21464259)) (.spT (.lf 14086978 18328553) (.lf 16466969 21416110))) (.lf 26063380 33968579))) (.spC (.spT (.spC (.spT (.lf 14080106 18292580) (.lf 16458937 21378631)) (.spT (.lf 14066383 18247462) (.lf 16442895 21330505))) (.lf 26050666 33892893)) (.spT (.spC (.spT (.lf 14045801 18204172) (.lf 16418836 21282704)) (.spT (.lf 13981665 18107968) (.lf 16418836 21250636))) (.lf 26037952 33806892)))) (.spC (.spC (.spT (.spC (.spT (.lf 13968014 18066174) (.lf 16402806 21205774)) (.spT (.lf 13954374 18021185) (.lf 16386788 21157719))) (.lf 26012531 33717735)) (.spT (.spC (.spT (.lf 13941638 17985993) (.lf 16371832 21119664)) (.spT (.lf 13928142 17941480) (.lf 16355983 21072118))) (.lf 25999829 33642174))) (.spC (.spT (.spC (.spT (.lf 13914593 17912303) (.lf 16340073 21039895)) (.spT (.lf 13907848 17866296) (.lf 16332152 20992372))) (.lf 26152651 33556287)) (.spT (.spC (.spT (.lf 13887578 17849033) (.lf 16308348 20970553)) (.spT (.lf 13874094 17804564) (.lf 16292515 20923053))) (.lf 26139887 33480836))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13867346 17768788) (.lf 16284590 20885761)) (.spT (.lf 13860608 17722826) (.lf 16276677 20838284))) (.lf 26127173 33405785)) (.spT (.spC (.spT (.lf 13847109 17688252) (.lf 16260825 20800676)) (.spT (.lf 13776886 17594642) (.lf 16252916 20769040))) (.lf 26114422 33330408))) (.spC (.spT (.spC (.spT (.lf 13766326 17553973) (.lf 16240459 20725938)) (.spT (.lf 13752856 17525295) (.lf 16224568 20694156))) (.lf 26101665 33265278)) (.spT (.spC (.spT (.lf 13750053 17485367) (.lf 16221261 20653582)) (.spT (.lf 13736651 17448930) (.lf 16205450 20614057))) (.lf 26101665 33193003)))) (.spC (.spC (.spT (.spC (.spT (.lf 13729977 17415519) (.lf 16197576 20579109)) (.spT (.lf 13723279 17385458) (.lf 16189675 20547504))) (.lf 26088982 33128239)) (.spT (.spC (.spT (.lf 13709884 17350328) (.lf 16173872 20509287)) (.spT (.lf 13703186 17312365) (.lf 16165971 20469781))) (.lf 26088982 33066319))) (.spC (.spT (.spC (.spT (.lf 13696499 17284933) (.lf 16158081 20440808)) (.spT (.lf 13683110 17256428) (.lf 16142287 20409219))) (.lf 26117509 33042642)) (.spT (.spC (.spT (.lf 13611895 17220079) (.lf 16132616 20370981)) (.spT (.lf 13605249 17190109) (.lf 16124739 20339472))) (.lf 26117509 32980752)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B9_sub_72_p0 c4_B9_sub_72_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B9_sub_72_p2 c4_B9_sub_72_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B9_sub_72_p4 c4_B9_sub_72_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B9_sub_72_p6 c4_B9_sub_72_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B9_sub_72_p8 c4_B9_sub_72_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B9_sub_72_p10 c4_B9_sub_72_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) c4_B9_sub_72_p12 c4_B9_sub_72_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) c4_B9_sub_72_p14 c4_B9_sub_72_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14913336 20235098) (.lf 17197361 23325248)) (.spT (.lf 14913336 20201575) (.lf 17197361 23291725))) (.lf 21752190 29493337)) (.spT (.spT (.lf 14903234 20169738) (.lf 17147092 23317837)) (.lf 21730968 29429672))) (.spT (.spC (.spT (.lf 14869687 20100716) (.lf 17147027 23181822)) (.spT (.lf 14840702 20039872) (.lf 17113602 23114972))) (.lf 21688525 29334174))) (.spC (.spT (.spC (.spT (.lf 14792845 19949208) (.lf 17096922 23054703)) (.spT (.lf 14797279 19896837) (.lf 17063529 22996267))) (.lf 21667386 29207093)) (.spT (.spC (.spT (.lf 14749563 19832824) (.lf 17046898 22929233)) (.spT (.lf 14720727 19772223) (.lf 17013571 22862578))) (.lf 21625108 29080259)))) (.spC (.spC (.spT (.spC (.spT (.lf 14672141 19690002) (.lf 16995783 22810322)) (.spT (.lf 14643568 19629883) (.lf 16962685 22744126))) (.lf 21583139 28964889)) (.spT (.spC (.spT (.lf 14627493 19571158) (.lf 16944064 22681982)) (.spT (.lf 14613291 19524827) (.lf 16927613 22632631))) (.lf 26194536 35081747))) (.spC (.spT (.spC (.spT (.lf 14598951 19484121) (.lf 16911002 22588876)) (.spT (.lf 14570604 19424476) (.lf 16878165 22523202))) (.lf 26227487 34964445)) (.spT (.spC (.spT (.lf 14549281 19371824) (.lf 16853465 22466015)) (.spT (.lf 14535128 19317454) (.lf 16837071 22408635))) (.lf 26189105 34839869))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14513991 19268064) (.lf 16812586 22354750)) (.spT (.lf 14499858 19221958) (.lf 16796216 22305638))) (.lf 26151021 34726980)) (.spT (.spC (.spT (.lf 14420152 19136684) (.lf 16779813 22250126)) (.spT (.lf 14424752 19110044) (.lf 16747104 22184708))) (.lf 26125482 34626628))) (.spC (.spT (.spC (.spT (.lf 14378015 19039089) (.lf 16730781 22143433)) (.spT (.lf 14363974 19017581) (.lf 16714443 22086248))) (.lf 26100019 34516042)) (.spT (.spC (.spT (.lf 14349964 18941570) (.lf 16698140 22039857)) (.spT (.lf 14328933 18897166) (.lf 16673668 21990913))) (.lf 26061824 34402517)))) (.spC (.spC (.spT (.spC (.spT (.lf 14314947 18844887) (.lf 16657393 21935614)) (.spT (.lf 14268438 18766512) (.lf 16641094 21886717))) (.lf 26036385 34302506)) (.spT (.spC (.spT (.lf 14247547 18718932) (.lf 16616729 21834569)) (.spT (.lf 14233593 18673159) (.lf 16600454 21785744))) (.lf 25998265 34199629))) (.spC (.spT (.spC (.spT (.lf 14187315 18635038) (.lf 16584259 21744586)) (.spT (.lf 14173406 18581179) (.lf 16568000 21687679))) (.lf 25972900 34089453)) (.spT (.spC (.spT (.lf 14162454 18546934) (.lf 16555197 21651033)) (.spT (.lf 14148690 18501685) (.lf 16539108 21602768))) (.lf 25960218 34003199)))))) = true) ∧
    (evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14135133 18458570) (.lf 16523261 21556682)) (.spT (.lf 14121383 18421401) (.lf 16507188 21516499))) (.lf 26101596 34071300)) (.spT (.spC (.spT (.lf 14100708 18373693) (.lf 16483019 21464259)) (.spT (.lf 14086978 18328553) (.lf 16466969 21416110))) (.lf 26063380 33968579))) (.spC (.spT (.spC (.spT (.lf 14080106 18292580) (.lf 16458937 21378631)) (.spT (.lf 14066383 18247462) (.lf 16442895 21330505))) (.lf 26050666 33892893)) (.spT (.spC (.spT (.lf 14045801 18204172) (.lf 16418836 21282704)) (.spT (.lf 13981665 18107968) (.lf 16418836 21250636))) (.lf 26037952 33806892)))) (.spC (.spC (.spT (.spC (.spT (.lf 13968014 18066174) (.lf 16402806 21205774)) (.spT (.lf 13954374 18021185) (.lf 16386788 21157719))) (.lf 26012531 33717735)) (.spT (.spC (.spT (.lf 13941638 17985993) (.lf 16371832 21119664)) (.spT (.lf 13928142 17941480) (.lf 16355983 21072118))) (.lf 25999829 33642174))) (.spC (.spT (.spC (.spT (.lf 13914593 17912303) (.lf 16340073 21039895)) (.spT (.lf 13907848 17866296) (.lf 16332152 20992372))) (.lf 26152651 33556287)) (.spT (.spC (.spT (.lf 13887578 17849033) (.lf 16308348 20970553)) (.spT (.lf 13874094 17804564) (.lf 16292515 20923053))) (.lf 26139887 33480836))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13867346 17768788) (.lf 16284590 20885761)) (.spT (.lf 13860608 17722826) (.lf 16276677 20838284))) (.lf 26127173 33405785)) (.spT (.spC (.spT (.lf 13847109 17688252) (.lf 16260825 20800676)) (.spT (.lf 13776886 17594642) (.lf 16252916 20769040))) (.lf 26114422 33330408))) (.spC (.spT (.spC (.spT (.lf 13766326 17553973) (.lf 16240459 20725938)) (.spT (.lf 13752856 17525295) (.lf 16224568 20694156))) (.lf 26101665 33265278)) (.spT (.spC (.spT (.lf 13750053 17485367) (.lf 16221261 20653582)) (.spT (.lf 13736651 17448930) (.lf 16205450 20614057))) (.lf 26101665 33193003)))) (.spC (.spC (.spT (.spC (.spT (.lf 13729977 17415519) (.lf 16197576 20579109)) (.spT (.lf 13723279 17385458) (.lf 16189675 20547504))) (.lf 26088982 33128239)) (.spT (.spC (.spT (.lf 13709884 17350328) (.lf 16173872 20509287)) (.spT (.lf 13703186 17312365) (.lf 16165971 20469781))) (.lf 26088982 33066319))) (.spC (.spT (.spC (.spT (.lf 13696499 17284933) (.lf 16158081 20440808)) (.spT (.lf 13683110 17256428) (.lf 16142287 20409219))) (.lf 26117509 33042642)) (.spT (.spC (.spT (.lf 13611895 17220079) (.lf 16132616 20370981)) (.spT (.lf 13605249 17190109) (.lf 16124739 20339472))) (.lf 26117509 32980752)))))) = true) :=
  ⟨c4_B9_sub_71, c4_B9_sub_72⟩
