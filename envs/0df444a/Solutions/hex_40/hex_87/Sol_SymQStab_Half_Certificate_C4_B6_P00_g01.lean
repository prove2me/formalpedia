-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:07:59.979929+00:00
-- url     : https://prove2.me/submissions/c92a3b61-2c02-4962-9180-724e4878db25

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

private theorem c4_B6_sub_5_p0 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8663869 14628169) (.lf 10462031 17652350)) (.spT (.lf 8638462 14585903) (.lf 10431350 17601216))) (.lf 13963010 23580493)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p1 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8621623 14544515) (.lf 10411016 17553949)) (.spT (.lf 8596290 14502373) (.lf 10380426 17502965))) (.lf 13922143 23485136)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p2 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8573506 14458776) (.lf 10352913 17451415)) (.spT (.lf 8556859 14414330) (.lf 10332811 17401159))) (.lf 13867931 23390189)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p3 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8535964 14374511) (.lf 10307579 17354045)) (.spT (.lf 8515215 14341665) (.lf 10282524 17313958))) (.lf 13827342 23295481)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p4 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8493286 14294242) (.lf 10256044 17258880)) (.spT (.lf 8476665 14259903) (.lf 10235973 17218739))) (.lf 13773221 23200757)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p5 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8457062 14212994) (.lf 10212301 17164987)) (.spT (.lf 8432333 14181812) (.lf 10182440 17125173))) (.lf 13732910 23113414)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p6 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8376246 14061782) (.lf 10162649 17078819)) (.spT (.lf 8351706 14060580) (.lf 10132876 17029196))) (.lf 13692833 23019811)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p7 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8335418 13987253) (.lf 10113114 16989583)) (.spT (.lf 8275621 13945120) (.lf 10088376 16940106))) (.lf 13652756 22932978)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p8 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8255907 13913165) (.lf 10064343 16901017)) (.spT (.lf 8231648 13872657) (.lf 10034771 16851730))) (.lf 13600223 22841257)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p9 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8219649 13834576) (.lf 10020144 16809306)) (.spT (.lf 8199493 13802557) (.lf 9995573 16769992))) (.lf 13560417 22761646)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p10 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8176957 13760201) (.lf 9968099 16719481)) (.spT (.lf 8169002 13733990) (.lf 9958403 16690391))) (.lf 13520767 22682267)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p11 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8149059 13694101) (.lf 9934090 16643284)) (.spT (.lf 8129231 13580349) (.lf 9909920 16599777))) (.lf 13481194 22603121)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p12 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8113507 13589394) (.lf 9890751 16564347)) (.spT (.lf 8097691 13551813) (.lf 9871471 16520966))) (.lf 13442003 22511678)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p13 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8058723 13497948) (.lf 9847413 16479098)) (.spT (.lf 8039058 13442783) (.lf 9823383 16435845))) (.lf 13402699 22433070)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p14 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8008166 13415093) (.lf 9809045 16403786)) (.spT (.lf 7988605 13384057) (.lf 9785086 16365451))) (.lf 13363523 22354730)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_5_p15 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7973023 13347115) (.lf 9766000 16322693)) (.spT (.lf 7961315 13279930) (.lf 9751659 16289231))) (.lf 13330929 22283023)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_5 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8663869 14628169) (.lf 10462031 17652350)) (.spT (.lf 8638462 14585903) (.lf 10431350 17601216))) (.lf 13963010 23580493)) (.spT (.spC (.spT (.lf 8621623 14544515) (.lf 10411016 17553949)) (.spT (.lf 8596290 14502373) (.lf 10380426 17502965))) (.lf 13922143 23485136))) (.spC (.spT (.spC (.spT (.lf 8573506 14458776) (.lf 10352913 17451415)) (.spT (.lf 8556859 14414330) (.lf 10332811 17401159))) (.lf 13867931 23390189)) (.spT (.spC (.spT (.lf 8535964 14374511) (.lf 10307579 17354045)) (.spT (.lf 8515215 14341665) (.lf 10282524 17313958))) (.lf 13827342 23295481)))) (.spC (.spC (.spT (.spC (.spT (.lf 8493286 14294242) (.lf 10256044 17258880)) (.spT (.lf 8476665 14259903) (.lf 10235973 17218739))) (.lf 13773221 23200757)) (.spT (.spC (.spT (.lf 8457062 14212994) (.lf 10212301 17164987)) (.spT (.lf 8432333 14181812) (.lf 10182440 17125173))) (.lf 13732910 23113414))) (.spC (.spT (.spC (.spT (.lf 8376246 14061782) (.lf 10162649 17078819)) (.spT (.lf 8351706 14060580) (.lf 10132876 17029196))) (.lf 13692833 23019811)) (.spT (.spC (.spT (.lf 8335418 13987253) (.lf 10113114 16989583)) (.spT (.lf 8275621 13945120) (.lf 10088376 16940106))) (.lf 13652756 22932978))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8255907 13913165) (.lf 10064343 16901017)) (.spT (.lf 8231648 13872657) (.lf 10034771 16851730))) (.lf 13600223 22841257)) (.spT (.spC (.spT (.lf 8219649 13834576) (.lf 10020144 16809306)) (.spT (.lf 8199493 13802557) (.lf 9995573 16769992))) (.lf 13560417 22761646))) (.spC (.spT (.spC (.spT (.lf 8176957 13760201) (.lf 9968099 16719481)) (.spT (.lf 8169002 13733990) (.lf 9958403 16690391))) (.lf 13520767 22682267)) (.spT (.spC (.spT (.lf 8149059 13694101) (.lf 9934090 16643284)) (.spT (.lf 8129231 13580349) (.lf 9909920 16599777))) (.lf 13481194 22603121)))) (.spC (.spC (.spT (.spC (.spT (.lf 8113507 13589394) (.lf 9890751 16564347)) (.spT (.lf 8097691 13551813) (.lf 9871471 16520966))) (.lf 13442003 22511678)) (.spT (.spC (.spT (.lf 8058723 13497948) (.lf 9847413 16479098)) (.spT (.lf 8039058 13442783) (.lf 9823383 16435845))) (.lf 13402699 22433070))) (.spC (.spT (.spC (.spT (.lf 8008166 13415093) (.lf 9809045 16403786)) (.spT (.lf 7988605 13384057) (.lf 9785086 16365451))) (.lf 13363523 22354730)) (.spT (.spC (.spT (.lf 7973023 13347115) (.lf 9766000 16322693)) (.spT (.lf 7961315 13279930) (.lf 9751659 16289231))) (.lf 13330929 22283023)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩) (by decide +kernel) c4_B6_sub_5_p0 c4_B6_sub_5_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩) (by decide +kernel) c4_B6_sub_5_p2 c4_B6_sub_5_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩) (by decide +kernel) c4_B6_sub_5_p4 c4_B6_sub_5_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩) (by decide +kernel) c4_B6_sub_5_p6 c4_B6_sub_5_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩) (by decide +kernel) c4_B6_sub_5_p8 c4_B6_sub_5_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩) (by decide +kernel) c4_B6_sub_5_p10 c4_B6_sub_5_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) c4_B6_sub_5_p12 c4_B6_sub_5_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) c4_B6_sub_5_p14 c4_B6_sub_5_p15))))

private theorem c4_B6_sub_6_p0 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 31356592 55137348) (.lf 31356592 55137348)) (.spC (.lf 30391773 52996657) (.lf 30391773 52996657))) (.spC (.spC (.lf 29640522 51286983) (.lf 29640522 51286983)) (.spC (.lf 29067204 49968353) (.lf 29067204 49968353)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_6_p1 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 28604801 48854305) (.lf 28604801 48854305)) (.spC (.lf 28216375 47910985) (.lf 28216375 47910985))) (.spC (.spC (.lf 27915896 47145648) (.lf 27915896 47145648)) (.spC (.lf 27671496 46493915) (.lf 27671496 46493915)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_6 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 31356592 55137348) (.lf 31356592 55137348)) (.spC (.lf 30391773 52996657) (.lf 30391773 52996657))) (.spC (.spC (.lf 29640522 51286983) (.lf 29640522 51286983)) (.spC (.lf 29067204 49968353) (.lf 29067204 49968353)))) (.spC (.spC (.spC (.lf 28604801 48854305) (.lf 28604801 48854305)) (.spC (.lf 28216375 47910985) (.lf 28216375 47910985))) (.spC (.spC (.lf 27915896 47145648) (.lf 27915896 47145648)) (.spC (.lf 27671496 46493915) (.lf 27671496 46493915))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B6_sub_6_p0 c4_B6_sub_6_p1)

private theorem c4_B6_sub_7_p0 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 51734871 91159730) (.lf 51734871 91159730)) (.spC (.lf 50836003 88962496) (.lf 50836003 88962496))) (.spC (.spC (.lf 50146137 87189053) (.lf 50146137 87189053)) (.spC (.lf 49755895 85823205) (.lf 49755895 85823205)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_7_p1 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 49380080 84782727) (.lf 49380080 84782727)) (.spC (.lf 49187565 83868281) (.lf 49187565 83868281))) (.spC (.spC (.lf 49043460 83147476) (.lf 49043460 83147476)) (.spC (.lf 48947766 82573308) (.lf 48947766 82573308)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_7 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 51734871 91159730) (.lf 51734871 91159730)) (.spC (.lf 50836003 88962496) (.lf 50836003 88962496))) (.spC (.spC (.lf 50146137 87189053) (.lf 50146137 87189053)) (.spC (.lf 49755895 85823205) (.lf 49755895 85823205)))) (.spC (.spC (.spC (.lf 49380080 84782727) (.lf 49380080 84782727)) (.spC (.lf 49187565 83868281) (.lf 49187565 83868281))) (.spC (.spC (.lf 49043460 83147476) (.lf 49043460 83147476)) (.spC (.lf 48947766 82573308) (.lf 48947766 82573308))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B6_sub_7_p0 c4_B6_sub_7_p1)

private theorem c4_B6_sub_8_p0 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 78521458 139908613) (.lf 92208685 164401545)) (.lf 91939332 163683269)) (.spC (.lf 91402721 161357955) (.lf 91402721 161357955))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_8_p1 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 91046807 159489213) (.lf 91046807 159489213)) (.spC (.lf 90869155 158156821) (.lf 90869155 158156821))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_8_p2 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 90869934 157099639) (.lf 90869934 157099639)) (.spC (.lf 90958674 156300977) (.lf 90958674 156300977))) (.spC (.spC (.lf 91092088 155722733) (.lf 91092088 155722733)) (.spC (.lf 91270176 155277513) (.lf 91270176 155277513)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_8 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 78521458 139908613) (.lf 92208685 164401545)) (.lf 91939332 163683269)) (.spC (.lf 91402721 161357955) (.lf 91402721 161357955))) (.spC (.spC (.lf 91046807 159489213) (.lf 91046807 159489213)) (.spC (.lf 90869155 158156821) (.lf 90869155 158156821)))) (.spC (.spC (.spC (.lf 90869934 157099639) (.lf 90869934 157099639)) (.spC (.lf 90958674 156300977) (.lf 90958674 156300977))) (.spC (.spC (.lf 91092088 155722733) (.lf 91092088 155722733)) (.spC (.lf 91270176 155277513) (.lf 91270176 155277513))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B6_sub_8_p0 c4_B6_sub_8_p1) c4_B6_sub_8_p2)

private theorem c4_B6_sub_9_p0 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 145708468 262026196) (.lf 171895704 311043330)) (.lf 171895704 309616462)) (.spC (.lf 172063407 305423884) (.lf 172063407 305423884))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_9_p1 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.lf 173241612 303561852) (.spT (.lf 145851100 253786544) (.lf 173664565 303308080))) (.spC (.spT (.lf 146492993 253143821) (.lf 174428867 302883302)) (.spT (.lf 147066352 253291827) (.lf 175111563 302541954)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_9 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 145708468 262026196) (.lf 171895704 311043330)) (.lf 171895704 309616462)) (.spC (.lf 172063407 305423884) (.lf 172063407 305423884))) (.spC (.spC (.lf 173241612 303561852) (.spT (.lf 145851100 253786544) (.lf 173664565 303308080))) (.spC (.spT (.lf 146492993 253143821) (.lf 174428867 302883302)) (.spT (.lf 147066352 253291827) (.lf 175111563 302541954))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B6_sub_9_p0 c4_B6_sub_9_p1)

theorem c4_B6_sub_10 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 277687406 511643399) (.lf 329111000 611919407)) (.spT (.lf 279317665 506546325) (.lf 331043158 607411037))) (.spC (.spT (.lf 282333268 503165062) (.lf 334617207 605118742)) (.spT (.lf 285519561 504493967) (.lf 338393554 604954553)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_11 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 534315407 1026922002) (.lf 633262705 1239658692)) (.spT (.lf 546446952 1021496018) (.lf 647640832 1236533013))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_12 :
    evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 1025755294 2106562076) (.lf 1193606160 2535514290)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8663869 14628169) (.lf 10462031 17652350)) (.spT (.lf 8638462 14585903) (.lf 10431350 17601216))) (.lf 13963010 23580493)) (.spT (.spC (.spT (.lf 8621623 14544515) (.lf 10411016 17553949)) (.spT (.lf 8596290 14502373) (.lf 10380426 17502965))) (.lf 13922143 23485136))) (.spC (.spT (.spC (.spT (.lf 8573506 14458776) (.lf 10352913 17451415)) (.spT (.lf 8556859 14414330) (.lf 10332811 17401159))) (.lf 13867931 23390189)) (.spT (.spC (.spT (.lf 8535964 14374511) (.lf 10307579 17354045)) (.spT (.lf 8515215 14341665) (.lf 10282524 17313958))) (.lf 13827342 23295481)))) (.spC (.spC (.spT (.spC (.spT (.lf 8493286 14294242) (.lf 10256044 17258880)) (.spT (.lf 8476665 14259903) (.lf 10235973 17218739))) (.lf 13773221 23200757)) (.spT (.spC (.spT (.lf 8457062 14212994) (.lf 10212301 17164987)) (.spT (.lf 8432333 14181812) (.lf 10182440 17125173))) (.lf 13732910 23113414))) (.spC (.spT (.spC (.spT (.lf 8376246 14061782) (.lf 10162649 17078819)) (.spT (.lf 8351706 14060580) (.lf 10132876 17029196))) (.lf 13692833 23019811)) (.spT (.spC (.spT (.lf 8335418 13987253) (.lf 10113114 16989583)) (.spT (.lf 8275621 13945120) (.lf 10088376 16940106))) (.lf 13652756 22932978))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8255907 13913165) (.lf 10064343 16901017)) (.spT (.lf 8231648 13872657) (.lf 10034771 16851730))) (.lf 13600223 22841257)) (.spT (.spC (.spT (.lf 8219649 13834576) (.lf 10020144 16809306)) (.spT (.lf 8199493 13802557) (.lf 9995573 16769992))) (.lf 13560417 22761646))) (.spC (.spT (.spC (.spT (.lf 8176957 13760201) (.lf 9968099 16719481)) (.spT (.lf 8169002 13733990) (.lf 9958403 16690391))) (.lf 13520767 22682267)) (.spT (.spC (.spT (.lf 8149059 13694101) (.lf 9934090 16643284)) (.spT (.lf 8129231 13580349) (.lf 9909920 16599777))) (.lf 13481194 22603121)))) (.spC (.spC (.spT (.spC (.spT (.lf 8113507 13589394) (.lf 9890751 16564347)) (.spT (.lf 8097691 13551813) (.lf 9871471 16520966))) (.lf 13442003 22511678)) (.spT (.spC (.spT (.lf 8058723 13497948) (.lf 9847413 16479098)) (.spT (.lf 8039058 13442783) (.lf 9823383 16435845))) (.lf 13402699 22433070))) (.spC (.spT (.spC (.spT (.lf 8008166 13415093) (.lf 9809045 16403786)) (.spT (.lf 7988605 13384057) (.lf 9785086 16365451))) (.lf 13363523 22354730)) (.spT (.spC (.spT (.lf 7973023 13347115) (.lf 9766000 16322693)) (.spT (.lf 7961315 13279930) (.lf 9751659 16289231))) (.lf 13330929 22283023)))))) = true) ∧
    (evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 31356592 55137348) (.lf 31356592 55137348)) (.spC (.lf 30391773 52996657) (.lf 30391773 52996657))) (.spC (.spC (.lf 29640522 51286983) (.lf 29640522 51286983)) (.spC (.lf 29067204 49968353) (.lf 29067204 49968353)))) (.spC (.spC (.spC (.lf 28604801 48854305) (.lf 28604801 48854305)) (.spC (.lf 28216375 47910985) (.lf 28216375 47910985))) (.spC (.spC (.lf 27915896 47145648) (.lf 27915896 47145648)) (.spC (.lf 27671496 46493915) (.lf 27671496 46493915))))) = true) ∧
    (evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 51734871 91159730) (.lf 51734871 91159730)) (.spC (.lf 50836003 88962496) (.lf 50836003 88962496))) (.spC (.spC (.lf 50146137 87189053) (.lf 50146137 87189053)) (.spC (.lf 49755895 85823205) (.lf 49755895 85823205)))) (.spC (.spC (.spC (.lf 49380080 84782727) (.lf 49380080 84782727)) (.spC (.lf 49187565 83868281) (.lf 49187565 83868281))) (.spC (.spC (.lf 49043460 83147476) (.lf 49043460 83147476)) (.spC (.lf 48947766 82573308) (.lf 48947766 82573308))))) = true) ∧
    (evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 78521458 139908613) (.lf 92208685 164401545)) (.lf 91939332 163683269)) (.spC (.lf 91402721 161357955) (.lf 91402721 161357955))) (.spC (.spC (.lf 91046807 159489213) (.lf 91046807 159489213)) (.spC (.lf 90869155 158156821) (.lf 90869155 158156821)))) (.spC (.spC (.spC (.lf 90869934 157099639) (.lf 90869934 157099639)) (.spC (.lf 90958674 156300977) (.lf 90958674 156300977))) (.spC (.spC (.lf 91092088 155722733) (.lf 91092088 155722733)) (.spC (.lf 91270176 155277513) (.lf 91270176 155277513))))) = true) ∧
    (evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 145708468 262026196) (.lf 171895704 311043330)) (.lf 171895704 309616462)) (.spC (.lf 172063407 305423884) (.lf 172063407 305423884))) (.spC (.spC (.lf 173241612 303561852) (.spT (.lf 145851100 253786544) (.lf 173664565 303308080))) (.spC (.spT (.lf 146492993 253143821) (.lf 174428867 302883302)) (.spT (.lf 147066352 253291827) (.lf 175111563 302541954))))) = true) ∧
    (evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 277687406 511643399) (.lf 329111000 611919407)) (.spT (.lf 279317665 506546325) (.lf 331043158 607411037))) (.spC (.spT (.lf 282333268 503165062) (.lf 334617207 605118742)) (.spT (.lf 285519561 504493967) (.lf 338393554 604954553)))) = true) ∧
    (evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 534315407 1026922002) (.lf 633262705 1239658692)) (.spT (.lf 546446952 1021496018) (.lf 647640832 1236533013))) = true) ∧
    (evalC4Tree fn4_B6_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 1025755294 2106562076) (.lf 1193606160 2535514290)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) :=
  ⟨c4_B6_sub_5, c4_B6_sub_6, c4_B6_sub_7, c4_B6_sub_8, c4_B6_sub_9, c4_B6_sub_10, c4_B6_sub_11, c4_B6_sub_12, c4_B6_bot_s0_2⟩
