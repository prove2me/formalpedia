-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P07_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:36:01.529362+00:00
-- url     : https://prove2.me/submissions/f099b171-dc6c-4eef-8ae0-42d2f63da96b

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

private theorem c4_B0d_sub_125_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37163437 37163437) (.lf 47182133 47182133)) (.spT (.lf 37123126 37123126) (.lf 47145513 47145513))) (.spC (.spT (.lf 37083755 37083755) (.lf 47109969 47109969)) (.spT (.lf 37045307 37045307) (.lf 47075482 47075482)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_125_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37007769 37007769) (.lf 47042034 47042034)) (.spT (.lf 36971123 36971123) (.lf 47009609 47009609))) (.spC (.spT (.lf 36935357 36935357) (.lf 46978190 46978190)) (.spT (.lf 36900456 36900456) (.lf 46947761 46947761)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_125_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36866405 36866405) (.lf 46918306 46918306)) (.spT (.lf 36833191 36833191) (.lf 46889810 46889810))) (.spC (.spT (.lf 36800800 36800800) (.lf 46862257 46862257)) (.spT (.lf 36769221 36769221) (.lf 46835633 46835633)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_125_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36738439 36738439) (.lf 46809922 46809922)) (.spT (.lf 36708443 36708443) (.lf 46785113 46785113))) (.spC (.spT (.lf 36679220 36679220) (.lf 46761189 46761189)) (.spT (.lf 36650758 36650758) (.lf 46738139 46738139)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_125_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36623047 36623047) (.lf 46715948 46715948)) (.spT (.lf 36596074 36596074) (.lf 46694605 46694605))) (.spC (.spT (.lf 36569828 36569828) (.lf 46674096 46674096)) (.spT (.lf 36544300 36544300) (.lf 46654410 46654410)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_125_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36519477 36519477) (.lf 46635534 46635534)) (.spT (.lf 36495351 36495351) (.lf 46617457 46617457))) (.spC (.spT (.lf 36471909 36471909) (.lf 46600167 46600167)) (.spT (.lf 36449144 36449144) (.lf 46583653 46583653)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_125_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36427045 36427045) (.lf 46567904 46567904)) (.spT (.lf 36405603 36405603) (.lf 46552910 46552910))) (.spC (.spT (.lf 36384807 36384807) (.lf 46538660 46538660)) (.spT (.lf 36364651 36364651) (.lf 46525143 46525143)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_125_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36345123 36345123) (.lf 46512351 46512351)) (.spT (.lf 36326217 36326217) (.lf 46500272 46500272))) (.spC (.spT (.lf 36307923 36307923) (.lf 46488898 46488898)) (.spT (.lf 36290233 36290233) (.lf 46478219 46478219)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_125 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37163437 37163437) (.lf 47182133 47182133)) (.spT (.lf 37123126 37123126) (.lf 47145513 47145513))) (.spC (.spT (.lf 37083755 37083755) (.lf 47109969 47109969)) (.spT (.lf 37045307 37045307) (.lf 47075482 47075482)))) (.spC (.spC (.spT (.lf 37007769 37007769) (.lf 47042034 47042034)) (.spT (.lf 36971123 36971123) (.lf 47009609 47009609))) (.spC (.spT (.lf 36935357 36935357) (.lf 46978190 46978190)) (.spT (.lf 36900456 36900456) (.lf 46947761 46947761))))) (.spC (.spC (.spC (.spT (.lf 36866405 36866405) (.lf 46918306 46918306)) (.spT (.lf 36833191 36833191) (.lf 46889810 46889810))) (.spC (.spT (.lf 36800800 36800800) (.lf 46862257 46862257)) (.spT (.lf 36769221 36769221) (.lf 46835633 46835633)))) (.spC (.spC (.spT (.lf 36738439 36738439) (.lf 46809922 46809922)) (.spT (.lf 36708443 36708443) (.lf 46785113 46785113))) (.spC (.spT (.lf 36679220 36679220) (.lf 46761189 46761189)) (.spT (.lf 36650758 36650758) (.lf 46738139 46738139)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36623047 36623047) (.lf 46715948 46715948)) (.spT (.lf 36596074 36596074) (.lf 46694605 46694605))) (.spC (.spT (.lf 36569828 36569828) (.lf 46674096 46674096)) (.spT (.lf 36544300 36544300) (.lf 46654410 46654410)))) (.spC (.spC (.spT (.lf 36519477 36519477) (.lf 46635534 46635534)) (.spT (.lf 36495351 36495351) (.lf 46617457 46617457))) (.spC (.spT (.lf 36471909 36471909) (.lf 46600167 46600167)) (.spT (.lf 36449144 36449144) (.lf 46583653 46583653))))) (.spC (.spC (.spC (.spT (.lf 36427045 36427045) (.lf 46567904 46567904)) (.spT (.lf 36405603 36405603) (.lf 46552910 46552910))) (.spC (.spT (.lf 36384807 36384807) (.lf 46538660 46538660)) (.spT (.lf 36364651 36364651) (.lf 46525143 46525143)))) (.spC (.spC (.spT (.lf 36345123 36345123) (.lf 46512351 46512351)) (.spT (.lf 36326217 36326217) (.lf 46500272 46500272))) (.spC (.spT (.lf 36307923 36307923) (.lf 46488898 46488898)) (.spT (.lf 36290233 36290233) (.lf 46478219 46478219))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B0d_sub_125_p0 c4_B0d_sub_125_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B0d_sub_125_p2 c4_B0d_sub_125_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B0d_sub_125_p4 c4_B0d_sub_125_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B0d_sub_125_p6 c4_B0d_sub_125_p7)))

private theorem c4_B0d_sub_126_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59046233 59046233) (.lf 62549691 65425294)) (.spT (.lf 58960029 58960029) (.lf 62458155 65303246))) (.lf 83970688 83970688)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58876062 58876062) (.lf 62366738 65208092)) (.spT (.lf 58794284 58794284) (.lf 62305833 65116735))) (.lf 83793007 83793007)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58714647 58714647) (.lf 62195660 65038049)) (.spT (.lf 58637108 58637108) (.lf 62165350 64947120))) (.lf 83626365 83626365)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58561620 58561620) (.lf 62074302 64882594)) (.spT (.lf 58488142 58488142) (.lf 62013801 64761591))) (.lf 83470301 83470301)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58416632 58416632) (.lf 61952973 64727047)) (.spT (.lf 58347049 58347049) (.lf 61892590 64606281))) (.lf 83324379 83324379)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58279355 58279355) (.lf 61832207 64567052)) (.spT (.lf 58213511 58213511) (.lf 61771883 64476566))) (.lf 83188189 83188189)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58149480 58149480) (.lf 61741648 64447580)) (.spT (.lf 58087227 58087227) (.lf 61681471 64327226))) (.lf 83061344 83061344)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58026716 58026716) (.lf 61621235 64292799)) (.spT (.lf 57967914 57967914) (.lf 61561117 64202622))) (.lf 82943478 82943478)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57910786 57910786) (.lf 61532401 64135583)) (.spT (.lf 57855302 57855302) (.lf 61472369 64075551))) (.lf 82834246 82834246)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57801430 57801430) (.lf 61412381 64016290)) (.spT (.lf 57749140 57749140) (.lf 61382410 63986318))) (.lf 82733323 82733323)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57698401 57698401) (.lf 61322495 63922094)) (.spT (.lf 57649186 57649186) (.lf 61292552 63862209))) (.lf 82640400 82640400)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57601465 57601465) (.lf 61232726 63798111)) (.spT (.lf 57555213 57555213) (.lf 61202812 63738284))) (.lf 82555184 82555184)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p12 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57510401 57510401) (.lf 61143044 63704083)) (.spT (.lf 57467006 57467006) (.lf 61143044 63644314))) (.lf 82477400 82477400)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p13 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57425000 57425000) (.lf 61113218 63614971)) (.spT (.lf 57384360 57384360) (.lf 61083363 63555261))) (.lf 82406784 82406784)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p14 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57345062 57345062) (.lf 61023726 63521169)) (.spT (.lf 57307082 57307082) (.lf 60993900 63461517))) (.lf 82343088 82343088)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_126_p15 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57270398 57270398) (.lf 60964118 63427238)) (.spT (.lf 57234987 57234987) (.lf 60934306 63397427))) (.lf 82286075 82286075)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_126 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59046233 59046233) (.lf 62549691 65425294)) (.spT (.lf 58960029 58960029) (.lf 62458155 65303246))) (.lf 83970688 83970688)) (.spT (.spC (.spT (.lf 58876062 58876062) (.lf 62366738 65208092)) (.spT (.lf 58794284 58794284) (.lf 62305833 65116735))) (.lf 83793007 83793007))) (.spC (.spT (.spC (.spT (.lf 58714647 58714647) (.lf 62195660 65038049)) (.spT (.lf 58637108 58637108) (.lf 62165350 64947120))) (.lf 83626365 83626365)) (.spT (.spC (.spT (.lf 58561620 58561620) (.lf 62074302 64882594)) (.spT (.lf 58488142 58488142) (.lf 62013801 64761591))) (.lf 83470301 83470301)))) (.spC (.spC (.spT (.spC (.spT (.lf 58416632 58416632) (.lf 61952973 64727047)) (.spT (.lf 58347049 58347049) (.lf 61892590 64606281))) (.lf 83324379 83324379)) (.spT (.spC (.spT (.lf 58279355 58279355) (.lf 61832207 64567052)) (.spT (.lf 58213511 58213511) (.lf 61771883 64476566))) (.lf 83188189 83188189))) (.spC (.spT (.spC (.spT (.lf 58149480 58149480) (.lf 61741648 64447580)) (.spT (.lf 58087227 58087227) (.lf 61681471 64327226))) (.lf 83061344 83061344)) (.spT (.spC (.spT (.lf 58026716 58026716) (.lf 61621235 64292799)) (.spT (.lf 57967914 57967914) (.lf 61561117 64202622))) (.lf 82943478 82943478))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57910786 57910786) (.lf 61532401 64135583)) (.spT (.lf 57855302 57855302) (.lf 61472369 64075551))) (.lf 82834246 82834246)) (.spT (.spC (.spT (.lf 57801430 57801430) (.lf 61412381 64016290)) (.spT (.lf 57749140 57749140) (.lf 61382410 63986318))) (.lf 82733323 82733323))) (.spC (.spT (.spC (.spT (.lf 57698401 57698401) (.lf 61322495 63922094)) (.spT (.lf 57649186 57649186) (.lf 61292552 63862209))) (.lf 82640400 82640400)) (.spT (.spC (.spT (.lf 57601465 57601465) (.lf 61232726 63798111)) (.spT (.lf 57555213 57555213) (.lf 61202812 63738284))) (.lf 82555184 82555184)))) (.spC (.spC (.spT (.spC (.spT (.lf 57510401 57510401) (.lf 61143044 63704083)) (.spT (.lf 57467006 57467006) (.lf 61143044 63644314))) (.lf 82477400 82477400)) (.spT (.spC (.spT (.lf 57425000 57425000) (.lf 61113218 63614971)) (.spT (.lf 57384360 57384360) (.lf 61083363 63555261))) (.lf 82406784 82406784))) (.spC (.spT (.spC (.spT (.lf 57345062 57345062) (.lf 61023726 63521169)) (.spT (.lf 57307082 57307082) (.lf 60993900 63461517))) (.lf 82343088 82343088)) (.spT (.spC (.spT (.lf 57270398 57270398) (.lf 60964118 63427238)) (.spT (.lf 57234987 57234987) (.lf 60934306 63397427))) (.lf 82286075 82286075)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) c4_B0d_sub_126_p0 c4_B0d_sub_126_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) c4_B0d_sub_126_p2 c4_B0d_sub_126_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) c4_B0d_sub_126_p4 c4_B0d_sub_126_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) c4_B0d_sub_126_p6 c4_B0d_sub_126_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) c4_B0d_sub_126_p8 c4_B0d_sub_126_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) c4_B0d_sub_126_p10 c4_B0d_sub_126_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) c4_B0d_sub_126_p12 c4_B0d_sub_126_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) c4_B0d_sub_126_p14 c4_B0d_sub_126_p15))))

private theorem c4_B0d_sub_127_p0 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57200828 57200828) (.lf 60936666 63366620)) (.spT (.lf 57167900 57167900) (.lf 60906868 63336822))) (.lf 82235522 82235522)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p1 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57136183 57136183) (.lf 60877187 63277823)) (.spT (.lf 57105656 57105656) (.lf 60847418 63248055))) (.lf 82191216 82191216)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p2 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57076299 57076299) (.lf 60817722 63213870)) (.spT (.lf 57048095 57048095) (.lf 60817722 63184115))) (.lf 82152953 82152953)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p3 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57021024 57021024) (.lf 60779485 63149901)) (.spT (.lf 56995067 56995067) (.lf 60779485 63149901))) (.lf 82120542 82120542)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p4 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56970208 56970208) (.lf 60749851 63086106)) (.spT (.lf 56946429 56946429) (.lf 60749851 63086106))) (.lf 82093798 82093798)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p5 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56923713 56923713) (.lf 60720188 63056664)) (.spT (.lf 56902044 56902044) (.lf 60720188 63056664))) (.lf 82072548 82072548)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p6 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56881406 56881406) (.lf 60690598 62992624)) (.spT (.lf 56861782 56861782) (.lf 60661007 62963033))) (.lf 82056625 82056625)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p7 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56843158 56843158) (.lf 60661007 62928600)) (.spT (.lf 56825519 56825519) (.lf 60661007 62928600))) (.lf 82045869 82045869)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p8 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56808850 56808850) (.lf 60631373 62899120)) (.spT (.lf 56793136 56793136) (.lf 60631373 62899120))) (.lf 82040131 82040131)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p9 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56778364 56778364) (.lf 60631373 62864687)) (.spT (.lf 56764520 56764520) (.lf 60631373 62864687))) (.lf 82039266 82039266)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p10 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56751590 56751590) (.lf 60601811 62850523)) (.spT (.lf 56739563 56739563) (.lf 60631402 62850523))) (.lf 82043136 82043136)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p11 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56728424 56728424) (.lf 60601811 62820933)) (.spT (.lf 56718161 56718161) (.lf 60601811 62820933))) (.lf 82051610 82051610)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p12 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56708763 56708763) (.lf 60601811 62786500)) (.spT (.lf 56700217 56700217) (.lf 60601811 62786500))) (.lf 82064562 82064562)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p13 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56692512 56692512) (.lf 60601811 62786500)) (.spT (.lf 56685636 56685636) (.lf 60601811 62786500))) (.lf 82081872 82081872)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p14 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56679578 56679578) (.lf 60601811 62751839)) (.spT (.lf 56674327 56674327) (.lf 60601811 62751839))) (.lf 82103425 82103425)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_127_p15 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56669872 56669872) (.lf 60601782 62776388)) (.spT (.lf 56666204 56666204) (.lf 60601782 62717149))) (.lf 82129113 82129113)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_127 :
    evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57200828 57200828) (.lf 60936666 63366620)) (.spT (.lf 57167900 57167900) (.lf 60906868 63336822))) (.lf 82235522 82235522)) (.spT (.spC (.spT (.lf 57136183 57136183) (.lf 60877187 63277823)) (.spT (.lf 57105656 57105656) (.lf 60847418 63248055))) (.lf 82191216 82191216))) (.spC (.spT (.spC (.spT (.lf 57076299 57076299) (.lf 60817722 63213870)) (.spT (.lf 57048095 57048095) (.lf 60817722 63184115))) (.lf 82152953 82152953)) (.spT (.spC (.spT (.lf 57021024 57021024) (.lf 60779485 63149901)) (.spT (.lf 56995067 56995067) (.lf 60779485 63149901))) (.lf 82120542 82120542)))) (.spC (.spC (.spT (.spC (.spT (.lf 56970208 56970208) (.lf 60749851 63086106)) (.spT (.lf 56946429 56946429) (.lf 60749851 63086106))) (.lf 82093798 82093798)) (.spT (.spC (.spT (.lf 56923713 56923713) (.lf 60720188 63056664)) (.spT (.lf 56902044 56902044) (.lf 60720188 63056664))) (.lf 82072548 82072548))) (.spC (.spT (.spC (.spT (.lf 56881406 56881406) (.lf 60690598 62992624)) (.spT (.lf 56861782 56861782) (.lf 60661007 62963033))) (.lf 82056625 82056625)) (.spT (.spC (.spT (.lf 56843158 56843158) (.lf 60661007 62928600)) (.spT (.lf 56825519 56825519) (.lf 60661007 62928600))) (.lf 82045869 82045869))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56808850 56808850) (.lf 60631373 62899120)) (.spT (.lf 56793136 56793136) (.lf 60631373 62899120))) (.lf 82040131 82040131)) (.spT (.spC (.spT (.lf 56778364 56778364) (.lf 60631373 62864687)) (.spT (.lf 56764520 56764520) (.lf 60631373 62864687))) (.lf 82039266 82039266))) (.spC (.spT (.spC (.spT (.lf 56751590 56751590) (.lf 60601811 62850523)) (.spT (.lf 56739563 56739563) (.lf 60631402 62850523))) (.lf 82043136 82043136)) (.spT (.spC (.spT (.lf 56728424 56728424) (.lf 60601811 62820933)) (.spT (.lf 56718161 56718161) (.lf 60601811 62820933))) (.lf 82051610 82051610)))) (.spC (.spC (.spT (.spC (.spT (.lf 56708763 56708763) (.lf 60601811 62786500)) (.spT (.lf 56700217 56700217) (.lf 60601811 62786500))) (.lf 82064562 82064562)) (.spT (.spC (.spT (.lf 56692512 56692512) (.lf 60601811 62786500)) (.spT (.lf 56685636 56685636) (.lf 60601811 62786500))) (.lf 82081872 82081872))) (.spC (.spT (.spC (.spT (.lf 56679578 56679578) (.lf 60601811 62751839)) (.spT (.lf 56674327 56674327) (.lf 60601811 62751839))) (.lf 82103425 82103425)) (.spT (.spC (.spT (.lf 56669872 56669872) (.lf 60601782 62776388)) (.spT (.lf 56666204 56666204) (.lf 60601782 62717149))) (.lf 82129113 82129113)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) c4_B0d_sub_127_p0 c4_B0d_sub_127_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) c4_B0d_sub_127_p2 c4_B0d_sub_127_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) c4_B0d_sub_127_p4 c4_B0d_sub_127_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) c4_B0d_sub_127_p6 c4_B0d_sub_127_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) c4_B0d_sub_127_p8 c4_B0d_sub_127_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) c4_B0d_sub_127_p10 c4_B0d_sub_127_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) c4_B0d_sub_127_p12 c4_B0d_sub_127_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) c4_B0d_sub_127_p14 c4_B0d_sub_127_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37163437 37163437) (.lf 47182133 47182133)) (.spT (.lf 37123126 37123126) (.lf 47145513 47145513))) (.spC (.spT (.lf 37083755 37083755) (.lf 47109969 47109969)) (.spT (.lf 37045307 37045307) (.lf 47075482 47075482)))) (.spC (.spC (.spT (.lf 37007769 37007769) (.lf 47042034 47042034)) (.spT (.lf 36971123 36971123) (.lf 47009609 47009609))) (.spC (.spT (.lf 36935357 36935357) (.lf 46978190 46978190)) (.spT (.lf 36900456 36900456) (.lf 46947761 46947761))))) (.spC (.spC (.spC (.spT (.lf 36866405 36866405) (.lf 46918306 46918306)) (.spT (.lf 36833191 36833191) (.lf 46889810 46889810))) (.spC (.spT (.lf 36800800 36800800) (.lf 46862257 46862257)) (.spT (.lf 36769221 36769221) (.lf 46835633 46835633)))) (.spC (.spC (.spT (.lf 36738439 36738439) (.lf 46809922 46809922)) (.spT (.lf 36708443 36708443) (.lf 46785113 46785113))) (.spC (.spT (.lf 36679220 36679220) (.lf 46761189 46761189)) (.spT (.lf 36650758 36650758) (.lf 46738139 46738139)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36623047 36623047) (.lf 46715948 46715948)) (.spT (.lf 36596074 36596074) (.lf 46694605 46694605))) (.spC (.spT (.lf 36569828 36569828) (.lf 46674096 46674096)) (.spT (.lf 36544300 36544300) (.lf 46654410 46654410)))) (.spC (.spC (.spT (.lf 36519477 36519477) (.lf 46635534 46635534)) (.spT (.lf 36495351 36495351) (.lf 46617457 46617457))) (.spC (.spT (.lf 36471909 36471909) (.lf 46600167 46600167)) (.spT (.lf 36449144 36449144) (.lf 46583653 46583653))))) (.spC (.spC (.spC (.spT (.lf 36427045 36427045) (.lf 46567904 46567904)) (.spT (.lf 36405603 36405603) (.lf 46552910 46552910))) (.spC (.spT (.lf 36384807 36384807) (.lf 46538660 46538660)) (.spT (.lf 36364651 36364651) (.lf 46525143 46525143)))) (.spC (.spC (.spT (.lf 36345123 36345123) (.lf 46512351 46512351)) (.spT (.lf 36326217 36326217) (.lf 46500272 46500272))) (.spC (.spT (.lf 36307923 36307923) (.lf 46488898 46488898)) (.spT (.lf 36290233 36290233) (.lf 46478219 46478219))))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59046233 59046233) (.lf 62549691 65425294)) (.spT (.lf 58960029 58960029) (.lf 62458155 65303246))) (.lf 83970688 83970688)) (.spT (.spC (.spT (.lf 58876062 58876062) (.lf 62366738 65208092)) (.spT (.lf 58794284 58794284) (.lf 62305833 65116735))) (.lf 83793007 83793007))) (.spC (.spT (.spC (.spT (.lf 58714647 58714647) (.lf 62195660 65038049)) (.spT (.lf 58637108 58637108) (.lf 62165350 64947120))) (.lf 83626365 83626365)) (.spT (.spC (.spT (.lf 58561620 58561620) (.lf 62074302 64882594)) (.spT (.lf 58488142 58488142) (.lf 62013801 64761591))) (.lf 83470301 83470301)))) (.spC (.spC (.spT (.spC (.spT (.lf 58416632 58416632) (.lf 61952973 64727047)) (.spT (.lf 58347049 58347049) (.lf 61892590 64606281))) (.lf 83324379 83324379)) (.spT (.spC (.spT (.lf 58279355 58279355) (.lf 61832207 64567052)) (.spT (.lf 58213511 58213511) (.lf 61771883 64476566))) (.lf 83188189 83188189))) (.spC (.spT (.spC (.spT (.lf 58149480 58149480) (.lf 61741648 64447580)) (.spT (.lf 58087227 58087227) (.lf 61681471 64327226))) (.lf 83061344 83061344)) (.spT (.spC (.spT (.lf 58026716 58026716) (.lf 61621235 64292799)) (.spT (.lf 57967914 57967914) (.lf 61561117 64202622))) (.lf 82943478 82943478))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57910786 57910786) (.lf 61532401 64135583)) (.spT (.lf 57855302 57855302) (.lf 61472369 64075551))) (.lf 82834246 82834246)) (.spT (.spC (.spT (.lf 57801430 57801430) (.lf 61412381 64016290)) (.spT (.lf 57749140 57749140) (.lf 61382410 63986318))) (.lf 82733323 82733323))) (.spC (.spT (.spC (.spT (.lf 57698401 57698401) (.lf 61322495 63922094)) (.spT (.lf 57649186 57649186) (.lf 61292552 63862209))) (.lf 82640400 82640400)) (.spT (.spC (.spT (.lf 57601465 57601465) (.lf 61232726 63798111)) (.spT (.lf 57555213 57555213) (.lf 61202812 63738284))) (.lf 82555184 82555184)))) (.spC (.spC (.spT (.spC (.spT (.lf 57510401 57510401) (.lf 61143044 63704083)) (.spT (.lf 57467006 57467006) (.lf 61143044 63644314))) (.lf 82477400 82477400)) (.spT (.spC (.spT (.lf 57425000 57425000) (.lf 61113218 63614971)) (.spT (.lf 57384360 57384360) (.lf 61083363 63555261))) (.lf 82406784 82406784))) (.spC (.spT (.spC (.spT (.lf 57345062 57345062) (.lf 61023726 63521169)) (.spT (.lf 57307082 57307082) (.lf 60993900 63461517))) (.lf 82343088 82343088)) (.spT (.spC (.spT (.lf 57270398 57270398) (.lf 60964118 63427238)) (.spT (.lf 57234987 57234987) (.lf 60934306 63397427))) (.lf 82286075 82286075)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57200828 57200828) (.lf 60936666 63366620)) (.spT (.lf 57167900 57167900) (.lf 60906868 63336822))) (.lf 82235522 82235522)) (.spT (.spC (.spT (.lf 57136183 57136183) (.lf 60877187 63277823)) (.spT (.lf 57105656 57105656) (.lf 60847418 63248055))) (.lf 82191216 82191216))) (.spC (.spT (.spC (.spT (.lf 57076299 57076299) (.lf 60817722 63213870)) (.spT (.lf 57048095 57048095) (.lf 60817722 63184115))) (.lf 82152953 82152953)) (.spT (.spC (.spT (.lf 57021024 57021024) (.lf 60779485 63149901)) (.spT (.lf 56995067 56995067) (.lf 60779485 63149901))) (.lf 82120542 82120542)))) (.spC (.spC (.spT (.spC (.spT (.lf 56970208 56970208) (.lf 60749851 63086106)) (.spT (.lf 56946429 56946429) (.lf 60749851 63086106))) (.lf 82093798 82093798)) (.spT (.spC (.spT (.lf 56923713 56923713) (.lf 60720188 63056664)) (.spT (.lf 56902044 56902044) (.lf 60720188 63056664))) (.lf 82072548 82072548))) (.spC (.spT (.spC (.spT (.lf 56881406 56881406) (.lf 60690598 62992624)) (.spT (.lf 56861782 56861782) (.lf 60661007 62963033))) (.lf 82056625 82056625)) (.spT (.spC (.spT (.lf 56843158 56843158) (.lf 60661007 62928600)) (.spT (.lf 56825519 56825519) (.lf 60661007 62928600))) (.lf 82045869 82045869))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56808850 56808850) (.lf 60631373 62899120)) (.spT (.lf 56793136 56793136) (.lf 60631373 62899120))) (.lf 82040131 82040131)) (.spT (.spC (.spT (.lf 56778364 56778364) (.lf 60631373 62864687)) (.spT (.lf 56764520 56764520) (.lf 60631373 62864687))) (.lf 82039266 82039266))) (.spC (.spT (.spC (.spT (.lf 56751590 56751590) (.lf 60601811 62850523)) (.spT (.lf 56739563 56739563) (.lf 60631402 62850523))) (.lf 82043136 82043136)) (.spT (.spC (.spT (.lf 56728424 56728424) (.lf 60601811 62820933)) (.spT (.lf 56718161 56718161) (.lf 60601811 62820933))) (.lf 82051610 82051610)))) (.spC (.spC (.spT (.spC (.spT (.lf 56708763 56708763) (.lf 60601811 62786500)) (.spT (.lf 56700217 56700217) (.lf 60601811 62786500))) (.lf 82064562 82064562)) (.spT (.spC (.spT (.lf 56692512 56692512) (.lf 60601811 62786500)) (.spT (.lf 56685636 56685636) (.lf 60601811 62786500))) (.lf 82081872 82081872))) (.spC (.spT (.spC (.spT (.lf 56679578 56679578) (.lf 60601811 62751839)) (.spT (.lf 56674327 56674327) (.lf 60601811 62751839))) (.lf 82103425 82103425)) (.spT (.spC (.spT (.lf 56669872 56669872) (.lf 60601782 62776388)) (.spT (.lf 56666204 56666204) (.lf 60601782 62717149))) (.lf 82129113 82129113)))))) = true) :=
  ⟨c4_B0d_sub_125, c4_B0d_sub_126, c4_B0d_sub_127⟩
