-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:42:28.623478+00:00
-- url     : https://prove2.me/submissions/94211409-dbdd-4f7c-84bf-94e4c82239aa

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_25_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56236843 56236843) (.lf 61634937 67783718)) (.spT (.lf 55945751 55945751) (.lf 61394645 67453317))) (.spC (.spT (.lf 55677245 55677245) (.lf 61185266 67184215)) (.spT (.lf 55429284 55429284) (.lf 61006362 66945676)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_25_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55200059 55200059) (.lf 60798345 66707884)) (.spT (.lf 54987965 54987965) (.lf 60620572 66470853))) (.spC (.spT (.lf 54791571 54791571) (.lf 60443088 66293311)) (.spT (.lf 54609596 54609596) (.lf 60325150 66116405)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_25_p2 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54440892 54440892) (.lf 60182146 65914594)) (.spT (.lf 54284428 54284428) (.lf 60064774 65767880))) (.spC (.spT (.lf 54139272 54139272) (.lf 59947661 65621538)) (.spT (.lf 54004584 54004584) (.lf 59859889 65475253)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_25_p3 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53879602 53879602) (.lf 59772032 65358210)) (.spT (.lf 53763632 53763632) (.lf 59713718 65270738))) (.spC (.spT (.lf 53656046 53656046) (.lf 59597204 65154224)) (.spT (.lf 53556269 53556269) (.lf 59539003 65066923)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_25_p4 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53463776 53463776) (.lf 59455996 64957448)) (.spT (.lf 53378087 53378087) (.lf 59426965 64899385))) (.spC (.spT (.lf 53298760 53298760) (.lf 59368987 64812362)) (.spT (.lf 53225392 53225392) (.lf 59339998 64754385)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_25_p5 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53157609 53157609) (.lf 59282049 64667447)) (.spT (.lf 53095069 53095069) (.lf 59253103 64638500))) (.spC (.spT (.lf 53037454 53037454) (.lf 59224185 64580636)) (.spT (.lf 52984472 52984472) (.lf 59195267 64522800)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_25_p6 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52935850 52935850) (.lf 59195534 64494304)) (.spT (.lf 52891338 52891338) (.lf 59166644 64436525))) (.spC (.spT (.lf 52850703 52850703) (.lf 59137754 64407635)) (.spT (.lf 52813727 52813727) (.lf 59137754 64378759)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_25_p7 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52780209 52780209) (.lf 59137783 64349939)) (.spT (.lf 52749960 52749960) (.lf 59137783 64349939))) (.spC (.spT (.lf 52722805 52722805) (.lf 59108907 64321077)) (.spT (.lf 52698581 52698581) (.lf 59108907 64292202)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_25 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 56236843 56236843) (.lf 61634937 67783718)) (.spT (.lf 55945751 55945751) (.lf 61394645 67453317))) (.spC (.spT (.lf 55677245 55677245) (.lf 61185266 67184215)) (.spT (.lf 55429284 55429284) (.lf 61006362 66945676)))) (.spC (.spC (.spT (.lf 55200059 55200059) (.lf 60798345 66707884)) (.spT (.lf 54987965 54987965) (.lf 60620572 66470853))) (.spC (.spT (.lf 54791571 54791571) (.lf 60443088 66293311)) (.spT (.lf 54609596 54609596) (.lf 60325150 66116405))))) (.spC (.spC (.spC (.spT (.lf 54440892 54440892) (.lf 60182146 65914594)) (.spT (.lf 54284428 54284428) (.lf 60064774 65767880))) (.spC (.spT (.lf 54139272 54139272) (.lf 59947661 65621538)) (.spT (.lf 54004584 54004584) (.lf 59859889 65475253)))) (.spC (.spC (.spT (.lf 53879602 53879602) (.lf 59772032 65358210)) (.spT (.lf 53763632 53763632) (.lf 59713718 65270738))) (.spC (.spT (.lf 53656046 53656046) (.lf 59597204 65154224)) (.spT (.lf 53556269 53556269) (.lf 59539003 65066923)))))) (.spC (.spC (.spC (.spC (.spT (.lf 53463776 53463776) (.lf 59455996 64957448)) (.spT (.lf 53378087 53378087) (.lf 59426965 64899385))) (.spC (.spT (.lf 53298760 53298760) (.lf 59368987 64812362)) (.spT (.lf 53225392 53225392) (.lf 59339998 64754385)))) (.spC (.spC (.spT (.lf 53157609 53157609) (.lf 59282049 64667447)) (.spT (.lf 53095069 53095069) (.lf 59253103 64638500))) (.spC (.spT (.lf 53037454 53037454) (.lf 59224185 64580636)) (.spT (.lf 52984472 52984472) (.lf 59195267 64522800))))) (.spC (.spC (.spC (.spT (.lf 52935850 52935850) (.lf 59195534 64494304)) (.spT (.lf 52891338 52891338) (.lf 59166644 64436525))) (.spC (.spT (.lf 52850703 52850703) (.lf 59137754 64407635)) (.spT (.lf 52813727 52813727) (.lf 59137754 64378759)))) (.spC (.spC (.spT (.lf 52780209 52780209) (.lf 59137783 64349939)) (.spT (.lf 52749960 52749960) (.lf 59137783 64349939))) (.spC (.spT (.lf 52722805 52722805) (.lf 59108907 64321077)) (.spT (.lf 52698581 52698581) (.lf 59108907 64292202))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B1a_sub_25_p0 c4_B1a_sub_25_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B1a_sub_25_p2 c4_B1a_sub_25_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B1a_sub_25_p4 c4_B1a_sub_25_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B1a_sub_25_p6 c4_B1a_sub_25_p7)))

private theorem c4_B1a_sub_26_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 98363202 98363202) (.lf 109202439 121646723)) (.spT (.lf 98021837 98021837) (.lf 108989361 121273837))) (.spC (.spT (.lf 97758295 97758295) (.lf 108883238 121008424)) (.spT (.lf 97559152 97559152) (.lf 108830072 120848927)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_26_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 97413768 97413768) (.lf 108776906 120689897)) (.spT (.lf 97313614 97313614) (.lf 108776906 120636783))) (.spC (.spT (.lf 97251774 97251774) (.lf 108830072 120583618)) (.spT (.lf 97222595 97222595) (.lf 108936403 120583618)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_26_p2 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 97221409 97221409) (.lf 109040348 120634602)) (.spT (.lf 97244337 97244337) (.lf 109146885 120687870))) (.spC (.spT (.lf 97288130 97288130) (.lf 109306820 120741164)) (.spT (.lf 97350050 97350050) (.lf 109467016 120847962)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_26_p3 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92926658 102112724) (.lf 109627762 120954995)) (.spT (.lf 93108333 102236631) (.lf 109842088 121115740))) (.spC (.spT (.lf 93244989 102370033) (.lf 110003305 121276851)) (.spT (.lf 93427197 102494304) (.lf 110218260 121438068)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_26 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 98363202 98363202) (.lf 109202439 121646723)) (.spT (.lf 98021837 98021837) (.lf 108989361 121273837))) (.spC (.spT (.lf 97758295 97758295) (.lf 108883238 121008424)) (.spT (.lf 97559152 97559152) (.lf 108830072 120848927)))) (.spC (.spC (.spT (.lf 97413768 97413768) (.lf 108776906 120689897)) (.spT (.lf 97313614 97313614) (.lf 108776906 120636783))) (.spC (.spT (.lf 97251774 97251774) (.lf 108830072 120583618)) (.spT (.lf 97222595 97222595) (.lf 108936403 120583618))))) (.spC (.spC (.spC (.spT (.lf 97221409 97221409) (.lf 109040348 120634602)) (.spT (.lf 97244337 97244337) (.lf 109146885 120687870))) (.spC (.spT (.lf 97288130 97288130) (.lf 109306820 120741164)) (.spT (.lf 97350050 97350050) (.lf 109467016 120847962)))) (.spC (.spC (.spT (.lf 92926658 102112724) (.lf 109627762 120954995)) (.spT (.lf 93108333 102236631) (.lf 109842088 121115740))) (.spC (.spT (.lf 93244989 102370033) (.lf 110003305 121276851)) (.spT (.lf 93427197 102494304) (.lf 110218260 121438068)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B1a_sub_26_p0 c4_B1a_sub_26_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B1a_sub_26_p2 c4_B1a_sub_26_p3))

private theorem c4_B1a_sub_27_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 171979209 194724727) (.lf 171979209 194724727)) (.lf 202887914 231973680)) (.spT (.spC (.lf 172652317 194876719) (.lf 172652317 194876719)) (.lf 203681996 232271461))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_27_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 173326910 195327338) (.lf 173326910 195327338)) (.lf 204477830 232868190)) (.spT (.spC (.lf 173542046 195907815) (.lf 173542046 195907815)) (.lf 205679462 233669278))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_27_p2 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 174387044 196522371) (.lf 174387044 196522371)) (.lf 206680941 234467700)) (.spT (.spC (.lf 175411845 197311532) (.lf 175411845 197311532)) (.lf 207895521 235479850))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_27_p3 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 176356280 198122952) (.lf 176356280 198122952)) (.lf 209014851 236496772)) (.spT (.spC (.lf 176657904 198285765) (.lf 176657904 198285765)) (.lf 259473428 259473428))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_27 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 171979209 194724727) (.lf 171979209 194724727)) (.lf 202887914 231973680)) (.spT (.spC (.lf 172652317 194876719) (.lf 172652317 194876719)) (.lf 203681996 232271461))) (.spC (.spT (.spC (.lf 173326910 195327338) (.lf 173326910 195327338)) (.lf 204477830 232868190)) (.spT (.spC (.lf 173542046 195907815) (.lf 173542046 195907815)) (.lf 205679462 233669278)))) (.spC (.spC (.spT (.spC (.lf 174387044 196522371) (.lf 174387044 196522371)) (.lf 206680941 234467700)) (.spT (.spC (.lf 175411845 197311532) (.lf 175411845 197311532)) (.lf 207895521 235479850))) (.spC (.spT (.spC (.lf 176356280 198122952) (.lf 176356280 198122952)) (.lf 209014851 236496772)) (.spT (.spC (.lf 176657904 198285765) (.lf 176657904 198285765)) (.lf 259473428 259473428))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B1a_sub_27_p0 c4_B1a_sub_27_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B1a_sub_27_p2 c4_B1a_sub_27_p3))

private theorem c4_B1a_sub_28_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 325136453 384254887) (.lf 325136453 384254887)) (.spC (.lf 444052100 543812590) (.lf 444052100 543812590))) (.spT (.spC (.lf 329931976 388388805) (.lf 329931976 388388805)) (.lf 450601541 549536136))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_28_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 334638939 392243751) (.lf 334638939 392243751)) (.lf 458579287 555690084)) (.spT (.spC (.lf 337755154 395615598) (.lf 339412441 396941428)) (.lf 465120752 561933587))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_28 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 325136453 384254887) (.lf 325136453 384254887)) (.spC (.lf 444052100 543812590) (.lf 444052100 543812590))) (.spT (.spC (.lf 329931976 388388805) (.lf 329931976 388388805)) (.lf 450601541 549536136))) (.spC (.spT (.spC (.lf 334638939 392243751) (.lf 334638939 392243751)) (.lf 458579287 555690084)) (.spT (.spC (.lf 337755154 395615598) (.lf 339412441 396941428)) (.lf 465120752 561933587)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B1a_sub_28_p0 c4_B1a_sub_28_p1)

private theorem c4_B1a_sub_29_p0 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 559948109 710035226) (.lf 616545015 796736869)) (.spT (.lf 568801044 717807722) (.lf 626292762 804656914))) (.spC (.lf 841346847 1166692942) (.lf 841346847 1166692942))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_29_p1 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 576562554 726928024) (.lf 636206956 813909444)) (.spT (.lf 585319751 734334869) (.lf 645870070 822637418))) (.lf 868918293 1188796705)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_29 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 559948109 710035226) (.lf 616545015 796736869)) (.spT (.lf 568801044 717807722) (.lf 626292762 804656914))) (.spC (.lf 841346847 1166692942) (.lf 841346847 1166692942))) (.spT (.spC (.spT (.lf 576562554 726928024) (.lf 636206956 813909444)) (.spT (.lf 585319751 734334869) (.lf 645870070 822637418))) (.lf 868918293 1188796705))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B1a_sub_29_p0 c4_B1a_sub_29_p1)

theorem c4_B1a_sub_30 :
    evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1050718903 1562562467) (.lf 1154437936 1779019580)) (.spT (.lf 1087166040 1591755932) (.lf 1194482860 1811055519))) (.lf 1375823908 2259516675)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 56236843 56236843) (.lf 61634937 67783718)) (.spT (.lf 55945751 55945751) (.lf 61394645 67453317))) (.spC (.spT (.lf 55677245 55677245) (.lf 61185266 67184215)) (.spT (.lf 55429284 55429284) (.lf 61006362 66945676)))) (.spC (.spC (.spT (.lf 55200059 55200059) (.lf 60798345 66707884)) (.spT (.lf 54987965 54987965) (.lf 60620572 66470853))) (.spC (.spT (.lf 54791571 54791571) (.lf 60443088 66293311)) (.spT (.lf 54609596 54609596) (.lf 60325150 66116405))))) (.spC (.spC (.spC (.spT (.lf 54440892 54440892) (.lf 60182146 65914594)) (.spT (.lf 54284428 54284428) (.lf 60064774 65767880))) (.spC (.spT (.lf 54139272 54139272) (.lf 59947661 65621538)) (.spT (.lf 54004584 54004584) (.lf 59859889 65475253)))) (.spC (.spC (.spT (.lf 53879602 53879602) (.lf 59772032 65358210)) (.spT (.lf 53763632 53763632) (.lf 59713718 65270738))) (.spC (.spT (.lf 53656046 53656046) (.lf 59597204 65154224)) (.spT (.lf 53556269 53556269) (.lf 59539003 65066923)))))) (.spC (.spC (.spC (.spC (.spT (.lf 53463776 53463776) (.lf 59455996 64957448)) (.spT (.lf 53378087 53378087) (.lf 59426965 64899385))) (.spC (.spT (.lf 53298760 53298760) (.lf 59368987 64812362)) (.spT (.lf 53225392 53225392) (.lf 59339998 64754385)))) (.spC (.spC (.spT (.lf 53157609 53157609) (.lf 59282049 64667447)) (.spT (.lf 53095069 53095069) (.lf 59253103 64638500))) (.spC (.spT (.lf 53037454 53037454) (.lf 59224185 64580636)) (.spT (.lf 52984472 52984472) (.lf 59195267 64522800))))) (.spC (.spC (.spC (.spT (.lf 52935850 52935850) (.lf 59195534 64494304)) (.spT (.lf 52891338 52891338) (.lf 59166644 64436525))) (.spC (.spT (.lf 52850703 52850703) (.lf 59137754 64407635)) (.spT (.lf 52813727 52813727) (.lf 59137754 64378759)))) (.spC (.spC (.spT (.lf 52780209 52780209) (.lf 59137783 64349939)) (.spT (.lf 52749960 52749960) (.lf 59137783 64349939))) (.spC (.spT (.lf 52722805 52722805) (.lf 59108907 64321077)) (.spT (.lf 52698581 52698581) (.lf 59108907 64292202))))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 98363202 98363202) (.lf 109202439 121646723)) (.spT (.lf 98021837 98021837) (.lf 108989361 121273837))) (.spC (.spT (.lf 97758295 97758295) (.lf 108883238 121008424)) (.spT (.lf 97559152 97559152) (.lf 108830072 120848927)))) (.spC (.spC (.spT (.lf 97413768 97413768) (.lf 108776906 120689897)) (.spT (.lf 97313614 97313614) (.lf 108776906 120636783))) (.spC (.spT (.lf 97251774 97251774) (.lf 108830072 120583618)) (.spT (.lf 97222595 97222595) (.lf 108936403 120583618))))) (.spC (.spC (.spC (.spT (.lf 97221409 97221409) (.lf 109040348 120634602)) (.spT (.lf 97244337 97244337) (.lf 109146885 120687870))) (.spC (.spT (.lf 97288130 97288130) (.lf 109306820 120741164)) (.spT (.lf 97350050 97350050) (.lf 109467016 120847962)))) (.spC (.spC (.spT (.lf 92926658 102112724) (.lf 109627762 120954995)) (.spT (.lf 93108333 102236631) (.lf 109842088 121115740))) (.spC (.spT (.lf 93244989 102370033) (.lf 110003305 121276851)) (.spT (.lf 93427197 102494304) (.lf 110218260 121438068)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 171979209 194724727) (.lf 171979209 194724727)) (.lf 202887914 231973680)) (.spT (.spC (.lf 172652317 194876719) (.lf 172652317 194876719)) (.lf 203681996 232271461))) (.spC (.spT (.spC (.lf 173326910 195327338) (.lf 173326910 195327338)) (.lf 204477830 232868190)) (.spT (.spC (.lf 173542046 195907815) (.lf 173542046 195907815)) (.lf 205679462 233669278)))) (.spC (.spC (.spT (.spC (.lf 174387044 196522371) (.lf 174387044 196522371)) (.lf 206680941 234467700)) (.spT (.spC (.lf 175411845 197311532) (.lf 175411845 197311532)) (.lf 207895521 235479850))) (.spC (.spT (.spC (.lf 176356280 198122952) (.lf 176356280 198122952)) (.lf 209014851 236496772)) (.spT (.spC (.lf 176657904 198285765) (.lf 176657904 198285765)) (.lf 259473428 259473428))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 325136453 384254887) (.lf 325136453 384254887)) (.spC (.lf 444052100 543812590) (.lf 444052100 543812590))) (.spT (.spC (.lf 329931976 388388805) (.lf 329931976 388388805)) (.lf 450601541 549536136))) (.spC (.spT (.spC (.lf 334638939 392243751) (.lf 334638939 392243751)) (.lf 458579287 555690084)) (.spT (.spC (.lf 337755154 395615598) (.lf 339412441 396941428)) (.lf 465120752 561933587)))) = true) ∧
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 559948109 710035226) (.lf 616545015 796736869)) (.spT (.lf 568801044 717807722) (.lf 626292762 804656914))) (.spC (.lf 841346847 1166692942) (.lf 841346847 1166692942))) (.spT (.spC (.spT (.lf 576562554 726928024) (.lf 636206956 813909444)) (.spT (.lf 585319751 734334869) (.lf 645870070 822637418))) (.lf 868918293 1188796705))) = true) ∧
    (evalC4Tree fn4_B1a_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1050718903 1562562467) (.lf 1154437936 1779019580)) (.spT (.lf 1087166040 1591755932) (.lf 1194482860 1811055519))) (.lf 1375823908 2259516675)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) :=
  ⟨c4_B1a_sub_25, c4_B1a_sub_26, c4_B1a_sub_27, c4_B1a_sub_28, c4_B1a_sub_29, c4_B1a_sub_30, c4_B1a_bot_s0_3⟩
