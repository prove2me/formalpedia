-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:26:53.196692+00:00
-- url     : https://prove2.me/submissions/5e13a929-7cb9-4493-8b49-514d13978786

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_93_p0 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40101465 48264612) (.lf 45424669 54741176)) (.spT (.lf 40023219 48055665) (.lf 45336035 54519592))) (.spC (.spT (.lf 39964705 47888280) (.lf 45269754 54342757)) (.spT (.lf 39817904 47676795) (.lf 45203474 54121821)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_93_p1 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39740323 47513119) (.lf 45115400 53945589)) (.spT (.lf 39701552 47409357) (.lf 45071385 53747521))) (.spC (.spT (.lf 39711755 47223429) (.lf 44983226 53549195)) (.spT (.lf 39653640 47057142) (.lf 44917397 53373651)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_93_p2 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39527305 46888562) (.lf 44873570 53198907)) (.spT (.lf 39469460 46722680) (.lf 44807902 53023791))) (.spC (.spT (.lf 39411710 46535246) (.lf 44742340 52827137)) (.spT (.lf 39354006 46391605) (.lf 44676831 52674284)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_93_p3 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39315733 46289140) (.lf 44633382 52478534)) (.spT (.lf 39345217 46145721) (.lf 44568033 52326053))) (.spC (.spT (.lf 39306831 46064618) (.lf 44524552 52151959)) (.spT (.lf 39268446 45896639) (.lf 44481071 51978035)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_93_p4 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39231130 45752724) (.lf 44438802 51828342)) (.spT (.lf 39173719 45588195) (.lf 44373770 51654922))) (.spC (.spT (.lf 39135473 45442408) (.lf 44330447 51503211)) (.spT (.lf 39097254 45275161) (.lf 44287155 51330046)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_93_p5 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39059120 45129683) (.lf 44243959 51178662)) (.spT (.lf 39020995 44984437) (.lf 44200773 51027512))) (.spC (.spT (.lf 38982898 44839239) (.lf 44157619 50876414)) (.spT (.lf 38944828 44694205) (.lf 44114496 50725484)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_93_p6 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38925830 44568069) (.lf 44092975 50596406)) (.spT (.lf 38887835 44423319) (.lf 44049937 50445771))) (.spC (.spT (.lf 38763926 44364660) (.lf 44006940 50295283)) (.spT (.lf 38745007 44238691) (.lf 43985463 50166419)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_93_p7 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38707133 44094395) (.lf 43942466 50016329)) (.spT (.lf 38669333 43971441) (.lf 43899554 49887592))) (.spC (.spT (.lf 38650544 43845954) (.lf 43878223 49759230)) (.spT (.lf 38631681 43720353) (.lf 43856808 49630744)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_93 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40101465 48264612) (.lf 45424669 54741176)) (.spT (.lf 40023219 48055665) (.lf 45336035 54519592))) (.spC (.spT (.lf 39964705 47888280) (.lf 45269754 54342757)) (.spT (.lf 39817904 47676795) (.lf 45203474 54121821)))) (.spC (.spC (.spT (.lf 39740323 47513119) (.lf 45115400 53945589)) (.spT (.lf 39701552 47409357) (.lf 45071385 53747521))) (.spC (.spT (.lf 39711755 47223429) (.lf 44983226 53549195)) (.spT (.lf 39653640 47057142) (.lf 44917397 53373651))))) (.spC (.spC (.spC (.spT (.lf 39527305 46888562) (.lf 44873570 53198907)) (.spT (.lf 39469460 46722680) (.lf 44807902 53023791))) (.spC (.spT (.lf 39411710 46535246) (.lf 44742340 52827137)) (.spT (.lf 39354006 46391605) (.lf 44676831 52674284)))) (.spC (.spC (.spT (.lf 39315733 46289140) (.lf 44633382 52478534)) (.spT (.lf 39345217 46145721) (.lf 44568033 52326053))) (.spC (.spT (.lf 39306831 46064618) (.lf 44524552 52151959)) (.spT (.lf 39268446 45896639) (.lf 44481071 51978035)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39231130 45752724) (.lf 44438802 51828342)) (.spT (.lf 39173719 45588195) (.lf 44373770 51654922))) (.spC (.spT (.lf 39135473 45442408) (.lf 44330447 51503211)) (.spT (.lf 39097254 45275161) (.lf 44287155 51330046)))) (.spC (.spC (.spT (.lf 39059120 45129683) (.lf 44243959 51178662)) (.spT (.lf 39020995 44984437) (.lf 44200773 51027512))) (.spC (.spT (.lf 38982898 44839239) (.lf 44157619 50876414)) (.spT (.lf 38944828 44694205) (.lf 44114496 50725484))))) (.spC (.spC (.spC (.spT (.lf 38925830 44568069) (.lf 44092975 50596406)) (.spT (.lf 38887835 44423319) (.lf 44049937 50445771))) (.spC (.spT (.lf 38763926 44364660) (.lf 44006940 50295283)) (.spT (.lf 38745007 44238691) (.lf 43985463 50166419)))) (.spC (.spC (.spT (.lf 38707133 44094395) (.lf 43942466 50016329)) (.spT (.lf 38669333 43971441) (.lf 43899554 49887592))) (.spC (.spT (.lf 38650544 43845954) (.lf 43878223 49759230)) (.spT (.lf 38631681 43720353) (.lf 43856808 49630744))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B11_sub_93_p0 c4_B11_sub_93_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B11_sub_93_p2 c4_B11_sub_93_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B11_sub_93_p4 c4_B11_sub_93_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B11_sub_93_p6 c4_B11_sub_93_p7)))

private theorem c4_B11_sub_94_p0 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66920837 80680534) (.lf 77519159 93398521)) (.spT (.lf 66659937 79824050) (.lf 77216940 92794083))) (.spC (.spT (.lf 66229081 79472490) (.lf 77066566 92116224)) (.spT (.lf 66035239 78832814) (.lf 76841006 91439542)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_94_p1 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65842336 78272520) (.lf 76616537 90842421)) (.spT (.lf 65649627 77636579) (.lf 76392293 90169690))) (.spC (.spT (.lf 65521780 77102598) (.lf 76243525 89611301)) (.spT (.lf 65393932 76569125) (.lf 76094758 89053422)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_94_p2 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65204002 76016873) (.lf 75873747 88464910)) (.spT (.lf 65076774 75523000) (.lf 75725701 87946748))) (.spC (.spT (.lf 65245021 75325171) (.lf 75577943 87429451)) (.spT (.lf 65117714 74832647) (.lf 75430474 86913309)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_94_p3 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64843925 74488921) (.lf 75283650 86399029)) (.spT (.lf 64780663 73986408) (.lf 75210202 85884897))) (.spC (.spT (.lf 64800746 73569177) (.lf 75063308 85444427)) (.spT (.lf 64591061 73251217) (.lf 74990075 84968416)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_94 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 66920837 80680534) (.lf 77519159 93398521)) (.spT (.lf 66659937 79824050) (.lf 77216940 92794083))) (.spC (.spT (.lf 66229081 79472490) (.lf 77066566 92116224)) (.spT (.lf 66035239 78832814) (.lf 76841006 91439542)))) (.spC (.spC (.spT (.lf 65842336 78272520) (.lf 76616537 90842421)) (.spT (.lf 65649627 77636579) (.lf 76392293 90169690))) (.spC (.spT (.lf 65521780 77102598) (.lf 76243525 89611301)) (.spT (.lf 65393932 76569125) (.lf 76094758 89053422))))) (.spC (.spC (.spC (.spT (.lf 65204002 76016873) (.lf 75873747 88464910)) (.spT (.lf 65076774 75523000) (.lf 75725701 87946748))) (.spC (.spT (.lf 65245021 75325171) (.lf 75577943 87429451)) (.spT (.lf 65117714 74832647) (.lf 75430474 86913309)))) (.spC (.spC (.spT (.lf 64843925 74488921) (.lf 75283650 86399029)) (.spT (.lf 64780663 73986408) (.lf 75210202 85884897))) (.spC (.spT (.lf 64800746 73569177) (.lf 75063308 85444427)) (.spT (.lf 64591061 73251217) (.lf 74990075 84968416)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B11_sub_94_p0 c4_B11_sub_94_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B11_sub_94_p2 c4_B11_sub_94_p3))

private theorem c4_B11_sub_95_p0 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 119733971 144414804) (.lf 141252980 170347968)) (.spT (.lf 119151040 142202890) (.lf 140565283 168009798))) (.spC (.spT (.lf 118455259 140439247) (.lf 139744453 165549578)) (.spT (.lf 117878553 138384369) (.lf 139064100 163372449)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_95_p1 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 117847432 137022762) (.lf 138389645 161349066)) (.spT (.lf 116849511 135094361) (.lf 137850114 159325826))) (.spC (.spT (.lf 117045416 133957690) (.lf 137447828 157581536)) (.spT (.lf 116167510 132283592) (.lf 137045541 155838295)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_95 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 119733971 144414804) (.lf 141252980 170347968)) (.spT (.lf 119151040 142202890) (.lf 140565283 168009798))) (.spC (.spT (.lf 118455259 140439247) (.lf 139744453 165549578)) (.spT (.lf 117878553 138384369) (.lf 139064100 163372449)))) (.spC (.spC (.spT (.lf 117847432 137022762) (.lf 138389645 161349066)) (.spT (.lf 116849511 135094361) (.lf 137850114 159325826))) (.spC (.spT (.lf 117045416 133957690) (.lf 137447828 157581536)) (.spT (.lf 116167510 132283592) (.lf 137045541 155838295))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B11_sub_95_p0 c4_B11_sub_95_p1)

private theorem c4_B11_sub_96_p0 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 224894578 270575465) (.lf 224894578 270575465)) (.lf 266541722 321072627)) (.spT (.spC (.lf 222706887 263542951) (.lf 222706887 263542951)) (.lf 305190920 361750502))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_96_p1 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 220979585 256742115) (.lf 220979585 256742115)) (.lf 302823876 352909157)) (.spT (.spC (.lf 219689821 251161099) (.lf 219689821 251161099)) (.lf 301056421 344732689))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_96 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 224894578 270575465) (.lf 224894578 270575465)) (.lf 266541722 321072627)) (.spT (.spC (.lf 222706887 263542951) (.lf 222706887 263542951)) (.lf 305190920 361750502))) (.spC (.spT (.spC (.lf 220979585 256742115) (.lf 220979585 256742115)) (.lf 302823876 352909157)) (.spT (.spC (.lf 219689821 251161099) (.lf 219689821 251161099)) (.lf 301056421 344732689)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B11_sub_96_p0 c4_B11_sub_96_p1)

private theorem c4_B11_sub_97_p0 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.lf 429290148 514733044) (.spT (.lf 387904419 460375791) (.lf 428032462 508863843))) (.lf 591022715 712406182)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_97_p1 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 383970462 448414093) (.lf 424606645 495684754)) (.spT (.lf 381799384 438017813) (.lf 421295872 484097049))) (.lf 582696058 677102856)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_97 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 429290148 514733044) (.spT (.lf 387904419 460375791) (.lf 428032462 508863843))) (.lf 591022715 712406182)) (.spT (.spC (.spT (.lf 383970462 448414093) (.lf 424606645 495684754)) (.spT (.lf 381799384 438017813) (.lf 421295872 484097049))) (.lf 582696058 677102856))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B11_sub_97_p0 c4_B11_sub_97_p1)

theorem c4_B11_sub_98 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 748366515 905952291) (.lf 825783741 1001110964)) (.spT (.lf 736786376 859488229) (.lf 813005656 949998624))) (.spC (.lf 1116899279 1339316111) (.lf 1109264225 1304413009))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_99 :
    evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1396941827 1684957819) (.lf 1664313488 2018421352)) (.spT (.lf 1916664270 2334952257) (.spC (.lf 2146347178 2627995967) (.lf 2146347178 2627995967)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B11_sub_101_p0 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16163755 18256693) (.lf 18766083 21188893)) (.spT (.lf 16163755 18238331) (.lf 18766083 21170531))) (.lf 29186447 32939003)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p1 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16146287 18207790) (.lf 18745803 21136822)) (.spT (.lf 16146287 18180384) (.lf 18745803 21109415))) (.lf 29092901 32775297)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p2 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16147986 18154301) (.lf 18747775 21083641)) (.spT (.lf 16147986 18126785) (.lf 18747775 21056124))) (.lf 29064518 32699582)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p3 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16140101 18134249) (.lf 18738620 21025560)) (.spT (.lf 16124308 18082180) (.lf 18720285 21007224))) (.lf 29050326 32626661)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p4 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16124297 18087975) (.lf 18720272 20976454)) (.spT (.lf 16116404 18034517) (.lf 18711109 20958128))) (.lf 29036086 32553543)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p5 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16108539 18035299) (.lf 18701977 20920955)) (.spT (.lf 16108539 18016982) (.lf 18701977 20902638))) (.lf 29021915 32492394)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p6 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16107813 17986557) (.lf 18701134 20872083)) (.spT (.lf 16136455 17960571) (.lf 18692003 20844689))) (.lf 29007744 32419609)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p7 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16099951 17941638) (.lf 18692007 20825757)) (.spT (.lf 16099951 17914258) (.lf 18692007 20798376))) (.lf 29086814 32358520)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p8 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16135520 17920051) (.lf 18690919 20767496)) (.spT (.lf 16119809 17868154) (.lf 18672719 20749296))) (.lf 29072660 32285616)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p9 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16091153 17847709) (.lf 18681793 20730251)) (.spT (.lf 16111938 17850587) (.lf 18663602 20693870))) (.lf 29058464 32224556)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p10 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16121504 17829410) (.lf 18674684 20674381)) (.spT (.lf 16105730 17804784) (.lf 18656411 20646972))) (.lf 29044296 32151945)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p11 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16104082 17783530) (.lf 18654502 20625427)) (.spT (.lf 16111930 17763963) (.lf 18663593 20607245))) (.lf 28951206 32000673)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p12 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16111899 17744835) (.lf 18663558 20588111)) (.spT (.lf 16104055 17718960) (.lf 18654471 20560852))) (.lf 29030101 31939625)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p13 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16104055 17697181) (.lf 18654471 20539073)) (.spT (.lf 16096211 17671306) (.lf 18645385 20511814))) (.lf 29030101 31881500)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p14 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16067601 17650907) (.lf 18654449 20492796)) (.spT (.lf 16088355 17617346) (.lf 18636285 20456468))) (.lf 29015933 31820605)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_101_p15 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16023339 17596931) (.lf 18645340 20437432)) (.spT (.lf 16023339 17578776) (.lf 18645340 20419277))) (.lf 29001765 31759710)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_101 :
    evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16163755 18256693) (.lf 18766083 21188893)) (.spT (.lf 16163755 18238331) (.lf 18766083 21170531))) (.lf 29186447 32939003)) (.spT (.spC (.spT (.lf 16146287 18207790) (.lf 18745803 21136822)) (.spT (.lf 16146287 18180384) (.lf 18745803 21109415))) (.lf 29092901 32775297))) (.spC (.spT (.spC (.spT (.lf 16147986 18154301) (.lf 18747775 21083641)) (.spT (.lf 16147986 18126785) (.lf 18747775 21056124))) (.lf 29064518 32699582)) (.spT (.spC (.spT (.lf 16140101 18134249) (.lf 18738620 21025560)) (.spT (.lf 16124308 18082180) (.lf 18720285 21007224))) (.lf 29050326 32626661)))) (.spC (.spC (.spT (.spC (.spT (.lf 16124297 18087975) (.lf 18720272 20976454)) (.spT (.lf 16116404 18034517) (.lf 18711109 20958128))) (.lf 29036086 32553543)) (.spT (.spC (.spT (.lf 16108539 18035299) (.lf 18701977 20920955)) (.spT (.lf 16108539 18016982) (.lf 18701977 20902638))) (.lf 29021915 32492394))) (.spC (.spT (.spC (.spT (.lf 16107813 17986557) (.lf 18701134 20872083)) (.spT (.lf 16136455 17960571) (.lf 18692003 20844689))) (.lf 29007744 32419609)) (.spT (.spC (.spT (.lf 16099951 17941638) (.lf 18692007 20825757)) (.spT (.lf 16099951 17914258) (.lf 18692007 20798376))) (.lf 29086814 32358520))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16135520 17920051) (.lf 18690919 20767496)) (.spT (.lf 16119809 17868154) (.lf 18672719 20749296))) (.lf 29072660 32285616)) (.spT (.spC (.spT (.lf 16091153 17847709) (.lf 18681793 20730251)) (.spT (.lf 16111938 17850587) (.lf 18663602 20693870))) (.lf 29058464 32224556))) (.spC (.spT (.spC (.spT (.lf 16121504 17829410) (.lf 18674684 20674381)) (.spT (.lf 16105730 17804784) (.lf 18656411 20646972))) (.lf 29044296 32151945)) (.spT (.spC (.spT (.lf 16104082 17783530) (.lf 18654502 20625427)) (.spT (.lf 16111930 17763963) (.lf 18663593 20607245))) (.lf 28951206 32000673)))) (.spC (.spC (.spT (.spC (.spT (.lf 16111899 17744835) (.lf 18663558 20588111)) (.spT (.lf 16104055 17718960) (.lf 18654471 20560852))) (.lf 29030101 31939625)) (.spT (.spC (.spT (.lf 16104055 17697181) (.lf 18654471 20539073)) (.spT (.lf 16096211 17671306) (.lf 18645385 20511814))) (.lf 29030101 31881500))) (.spC (.spT (.spC (.spT (.lf 16067601 17650907) (.lf 18654449 20492796)) (.spT (.lf 16088355 17617346) (.lf 18636285 20456468))) (.lf 29015933 31820605)) (.spT (.spC (.spT (.lf 16023339 17596931) (.lf 18645340 20437432)) (.spT (.lf 16023339 17578776) (.lf 18645340 20419277))) (.lf 29001765 31759710)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) c4_B11_sub_101_p0 c4_B11_sub_101_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) c4_B11_sub_101_p2 c4_B11_sub_101_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) c4_B11_sub_101_p4 c4_B11_sub_101_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) c4_B11_sub_101_p6 c4_B11_sub_101_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) c4_B11_sub_101_p8 c4_B11_sub_101_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) c4_B11_sub_101_p10 c4_B11_sub_101_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) c4_B11_sub_101_p12 c4_B11_sub_101_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) c4_B11_sub_101_p14 c4_B11_sub_101_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40101465 48264612) (.lf 45424669 54741176)) (.spT (.lf 40023219 48055665) (.lf 45336035 54519592))) (.spC (.spT (.lf 39964705 47888280) (.lf 45269754 54342757)) (.spT (.lf 39817904 47676795) (.lf 45203474 54121821)))) (.spC (.spC (.spT (.lf 39740323 47513119) (.lf 45115400 53945589)) (.spT (.lf 39701552 47409357) (.lf 45071385 53747521))) (.spC (.spT (.lf 39711755 47223429) (.lf 44983226 53549195)) (.spT (.lf 39653640 47057142) (.lf 44917397 53373651))))) (.spC (.spC (.spC (.spT (.lf 39527305 46888562) (.lf 44873570 53198907)) (.spT (.lf 39469460 46722680) (.lf 44807902 53023791))) (.spC (.spT (.lf 39411710 46535246) (.lf 44742340 52827137)) (.spT (.lf 39354006 46391605) (.lf 44676831 52674284)))) (.spC (.spC (.spT (.lf 39315733 46289140) (.lf 44633382 52478534)) (.spT (.lf 39345217 46145721) (.lf 44568033 52326053))) (.spC (.spT (.lf 39306831 46064618) (.lf 44524552 52151959)) (.spT (.lf 39268446 45896639) (.lf 44481071 51978035)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39231130 45752724) (.lf 44438802 51828342)) (.spT (.lf 39173719 45588195) (.lf 44373770 51654922))) (.spC (.spT (.lf 39135473 45442408) (.lf 44330447 51503211)) (.spT (.lf 39097254 45275161) (.lf 44287155 51330046)))) (.spC (.spC (.spT (.lf 39059120 45129683) (.lf 44243959 51178662)) (.spT (.lf 39020995 44984437) (.lf 44200773 51027512))) (.spC (.spT (.lf 38982898 44839239) (.lf 44157619 50876414)) (.spT (.lf 38944828 44694205) (.lf 44114496 50725484))))) (.spC (.spC (.spC (.spT (.lf 38925830 44568069) (.lf 44092975 50596406)) (.spT (.lf 38887835 44423319) (.lf 44049937 50445771))) (.spC (.spT (.lf 38763926 44364660) (.lf 44006940 50295283)) (.spT (.lf 38745007 44238691) (.lf 43985463 50166419)))) (.spC (.spC (.spT (.lf 38707133 44094395) (.lf 43942466 50016329)) (.spT (.lf 38669333 43971441) (.lf 43899554 49887592))) (.spC (.spT (.lf 38650544 43845954) (.lf 43878223 49759230)) (.spT (.lf 38631681 43720353) (.lf 43856808 49630744))))))) = true) ∧
    (evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 66920837 80680534) (.lf 77519159 93398521)) (.spT (.lf 66659937 79824050) (.lf 77216940 92794083))) (.spC (.spT (.lf 66229081 79472490) (.lf 77066566 92116224)) (.spT (.lf 66035239 78832814) (.lf 76841006 91439542)))) (.spC (.spC (.spT (.lf 65842336 78272520) (.lf 76616537 90842421)) (.spT (.lf 65649627 77636579) (.lf 76392293 90169690))) (.spC (.spT (.lf 65521780 77102598) (.lf 76243525 89611301)) (.spT (.lf 65393932 76569125) (.lf 76094758 89053422))))) (.spC (.spC (.spC (.spT (.lf 65204002 76016873) (.lf 75873747 88464910)) (.spT (.lf 65076774 75523000) (.lf 75725701 87946748))) (.spC (.spT (.lf 65245021 75325171) (.lf 75577943 87429451)) (.spT (.lf 65117714 74832647) (.lf 75430474 86913309)))) (.spC (.spC (.spT (.lf 64843925 74488921) (.lf 75283650 86399029)) (.spT (.lf 64780663 73986408) (.lf 75210202 85884897))) (.spC (.spT (.lf 64800746 73569177) (.lf 75063308 85444427)) (.spT (.lf 64591061 73251217) (.lf 74990075 84968416)))))) = true) ∧
    (evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 119733971 144414804) (.lf 141252980 170347968)) (.spT (.lf 119151040 142202890) (.lf 140565283 168009798))) (.spC (.spT (.lf 118455259 140439247) (.lf 139744453 165549578)) (.spT (.lf 117878553 138384369) (.lf 139064100 163372449)))) (.spC (.spC (.spT (.lf 117847432 137022762) (.lf 138389645 161349066)) (.spT (.lf 116849511 135094361) (.lf 137850114 159325826))) (.spC (.spT (.lf 117045416 133957690) (.lf 137447828 157581536)) (.spT (.lf 116167510 132283592) (.lf 137045541 155838295))))) = true) ∧
    (evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 224894578 270575465) (.lf 224894578 270575465)) (.lf 266541722 321072627)) (.spT (.spC (.lf 222706887 263542951) (.lf 222706887 263542951)) (.lf 305190920 361750502))) (.spC (.spT (.spC (.lf 220979585 256742115) (.lf 220979585 256742115)) (.lf 302823876 352909157)) (.spT (.spC (.lf 219689821 251161099) (.lf 219689821 251161099)) (.lf 301056421 344732689)))) = true) ∧
    (evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 429290148 514733044) (.spT (.lf 387904419 460375791) (.lf 428032462 508863843))) (.lf 591022715 712406182)) (.spT (.spC (.spT (.lf 383970462 448414093) (.lf 424606645 495684754)) (.spT (.lf 381799384 438017813) (.lf 421295872 484097049))) (.lf 582696058 677102856))) = true) ∧
    (evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 748366515 905952291) (.lf 825783741 1001110964)) (.spT (.lf 736786376 859488229) (.lf 813005656 949998624))) (.spC (.lf 1116899279 1339316111) (.lf 1109264225 1304413009))) = true) ∧
    (evalC4Tree fn4_B11_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1396941827 1684957819) (.lf 1664313488 2018421352)) (.spT (.lf 1916664270 2334952257) (.spC (.lf 2146347178 2627995967) (.lf 2146347178 2627995967)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B11_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16163755 18256693) (.lf 18766083 21188893)) (.spT (.lf 16163755 18238331) (.lf 18766083 21170531))) (.lf 29186447 32939003)) (.spT (.spC (.spT (.lf 16146287 18207790) (.lf 18745803 21136822)) (.spT (.lf 16146287 18180384) (.lf 18745803 21109415))) (.lf 29092901 32775297))) (.spC (.spT (.spC (.spT (.lf 16147986 18154301) (.lf 18747775 21083641)) (.spT (.lf 16147986 18126785) (.lf 18747775 21056124))) (.lf 29064518 32699582)) (.spT (.spC (.spT (.lf 16140101 18134249) (.lf 18738620 21025560)) (.spT (.lf 16124308 18082180) (.lf 18720285 21007224))) (.lf 29050326 32626661)))) (.spC (.spC (.spT (.spC (.spT (.lf 16124297 18087975) (.lf 18720272 20976454)) (.spT (.lf 16116404 18034517) (.lf 18711109 20958128))) (.lf 29036086 32553543)) (.spT (.spC (.spT (.lf 16108539 18035299) (.lf 18701977 20920955)) (.spT (.lf 16108539 18016982) (.lf 18701977 20902638))) (.lf 29021915 32492394))) (.spC (.spT (.spC (.spT (.lf 16107813 17986557) (.lf 18701134 20872083)) (.spT (.lf 16136455 17960571) (.lf 18692003 20844689))) (.lf 29007744 32419609)) (.spT (.spC (.spT (.lf 16099951 17941638) (.lf 18692007 20825757)) (.spT (.lf 16099951 17914258) (.lf 18692007 20798376))) (.lf 29086814 32358520))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16135520 17920051) (.lf 18690919 20767496)) (.spT (.lf 16119809 17868154) (.lf 18672719 20749296))) (.lf 29072660 32285616)) (.spT (.spC (.spT (.lf 16091153 17847709) (.lf 18681793 20730251)) (.spT (.lf 16111938 17850587) (.lf 18663602 20693870))) (.lf 29058464 32224556))) (.spC (.spT (.spC (.spT (.lf 16121504 17829410) (.lf 18674684 20674381)) (.spT (.lf 16105730 17804784) (.lf 18656411 20646972))) (.lf 29044296 32151945)) (.spT (.spC (.spT (.lf 16104082 17783530) (.lf 18654502 20625427)) (.spT (.lf 16111930 17763963) (.lf 18663593 20607245))) (.lf 28951206 32000673)))) (.spC (.spC (.spT (.spC (.spT (.lf 16111899 17744835) (.lf 18663558 20588111)) (.spT (.lf 16104055 17718960) (.lf 18654471 20560852))) (.lf 29030101 31939625)) (.spT (.spC (.spT (.lf 16104055 17697181) (.lf 18654471 20539073)) (.spT (.lf 16096211 17671306) (.lf 18645385 20511814))) (.lf 29030101 31881500))) (.spC (.spT (.spC (.spT (.lf 16067601 17650907) (.lf 18654449 20492796)) (.spT (.lf 16088355 17617346) (.lf 18636285 20456468))) (.lf 29015933 31820605)) (.spT (.spC (.spT (.lf 16023339 17596931) (.lf 18645340 20437432)) (.spT (.lf 16023339 17578776) (.lf 18645340 20419277))) (.lf 29001765 31759710)))))) = true) :=
  ⟨c4_B11_sub_93, c4_B11_sub_94, c4_B11_sub_95, c4_B11_sub_96, c4_B11_sub_97, c4_B11_sub_98, c4_B11_sub_99, c4_B11_bot_s2_1, c4_B11_sub_101⟩
