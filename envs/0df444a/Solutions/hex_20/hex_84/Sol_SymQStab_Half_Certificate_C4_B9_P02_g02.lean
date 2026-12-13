-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:31:34.857821+00:00
-- url     : https://prove2.me/submissions/1497412f-73f0-478e-920c-b40e9a35210e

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

private theorem c4_B9_sub_63_p0 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 37630661 55736316) (.lf 37630661 55736316)) (.spC (.lf 37465775 55168375) (.lf 37465775 55168375))) (.spC (.spC (.lf 37338172 54639713) (.lf 37338172 54639713)) (.spC (.lf 37228889 54129728) (.lf 37228889 54129728)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_63_p1 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 37156317 53693232) (.lf 37156317 53693232)) (.spC (.lf 37047673 53258655) (.lf 37047673 53258655))) (.spC (.spC (.lf 37011176 52895659) (.lf 37011176 52895659)) (.spC (.lf 36939029 52498853) (.lf 36939029 52498853)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_63_p2 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 36922590 52162445) (.lf 36922590 52162445)) (.spC (.lf 36904570 51838089) (.spC (.lf 36886550 51766010) (.lf 36886550 51766010)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_63_p3 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 36886568 51604315) (.lf 36886568 51604315)) (.spC (.lf 36886568 51460227) (.spT (.lf 32563923 45390513) (.lf 36886568 51442216)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_63_p4 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32419835 45174381) (.lf 36886568 51370172)) (.spT (.lf 32419835 45102337) (.lf 36886568 51298128))) (.spC (.spT (.lf 32419835 45030293) (.lf 36886568 51226083)) (.spT (.lf 32419835 44976260) (.lf 36886568 51172050)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_63_p5 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32419820 44904781) (.lf 36886550 51100569)) (.spT (.lf 32419820 44832737) (.lf 36886550 51028525))) (.spC (.spT (.lf 32419820 44778704) (.lf 36886550 50974492)) (.spT (.lf 32435650 44721646) (.lf 36904561 50920459)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_63_p6 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32435657 44649521) (.lf 36904570 50848335)) (.spT (.lf 32435657 44595462) (.lf 36904570 50794276))) (.spC (.spT (.lf 32435650 44541421) (.lf 36904561 50740234)) (.spT (.lf 32451495 44484307) (.lf 36922590 50686148)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_63_p7 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32451480 44412424) (.lf 36922572 50614263)) (.spT (.lf 32467325 44373339) (.lf 36940601 50578206))) (.spC (.spT (.lf 32467333 44301179) (.lf 36940610 50506047)) (.spT (.lf 32483186 44262075) (.lf 36958647 50469972)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_63_p8 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32483171 44208018) (.lf 36958630 50415913)) (.spT (.lf 32499031 44150848) (.lf 36976676 50361774))) (.spC (.spT (.lf 32499039 44096673) (.lf 36976685 50307600)) (.spT (.lf 32370397 44057530) (.lf 36994740 50271490)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_63 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 37630661 55736316) (.lf 37630661 55736316)) (.spC (.lf 37465775 55168375) (.lf 37465775 55168375))) (.spC (.spC (.lf 37338172 54639713) (.lf 37338172 54639713)) (.spC (.lf 37228889 54129728) (.lf 37228889 54129728)))) (.spC (.spC (.spC (.lf 37156317 53693232) (.lf 37156317 53693232)) (.spC (.lf 37047673 53258655) (.lf 37047673 53258655))) (.spC (.spC (.lf 37011176 52895659) (.lf 37011176 52895659)) (.spC (.lf 36939029 52498853) (.lf 36939029 52498853))))) (.spC (.spC (.spC (.spC (.lf 36922590 52162445) (.lf 36922590 52162445)) (.spC (.lf 36904570 51838089) (.spC (.lf 36886550 51766010) (.lf 36886550 51766010)))) (.spC (.spC (.spC (.lf 36886568 51604315) (.lf 36886568 51604315)) (.spC (.lf 36886568 51460227) (.spT (.lf 32563923 45390513) (.lf 36886568 51442216)))) (.spC (.spC (.spT (.lf 32419835 45174381) (.lf 36886568 51370172)) (.spT (.lf 32419835 45102337) (.lf 36886568 51298128))) (.spC (.spT (.lf 32419835 45030293) (.lf 36886568 51226083)) (.spT (.lf 32419835 44976260) (.lf 36886568 51172050)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32419820 44904781) (.lf 36886550 51100569)) (.spT (.lf 32419820 44832737) (.lf 36886550 51028525))) (.spC (.spT (.lf 32419820 44778704) (.lf 36886550 50974492)) (.spT (.lf 32435650 44721646) (.lf 36904561 50920459)))) (.spC (.spC (.spT (.lf 32435657 44649521) (.lf 36904570 50848335)) (.spT (.lf 32435657 44595462) (.lf 36904570 50794276))) (.spC (.spT (.lf 32435650 44541421) (.lf 36904561 50740234)) (.spT (.lf 32451495 44484307) (.lf 36922590 50686148))))) (.spC (.spC (.spC (.spT (.lf 32451480 44412424) (.lf 36922572 50614263)) (.spT (.lf 32467325 44373339) (.lf 36940601 50578206))) (.spC (.spT (.lf 32467333 44301179) (.lf 36940610 50506047)) (.spT (.lf 32483186 44262075) (.lf 36958647 50469972)))) (.spC (.spC (.spT (.lf 32483171 44208018) (.lf 36958630 50415913)) (.spT (.lf 32499031 44150848) (.lf 36976676 50361774))) (.spC (.spT (.lf 32499039 44096673) (.lf 36976685 50307600)) (.spT (.lf 32370397 44057530) (.lf 36994740 50271490)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B9_sub_63_p0 c4_B9_sub_63_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B9_sub_63_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B9_sub_63_p3 c4_B9_sub_63_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B9_sub_63_p5 c4_B9_sub_63_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B9_sub_63_p7 c4_B9_sub_63_p8))))

private theorem c4_B9_sub_64_p0 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54796026 81380483) (.lf 63188211 93968759)) (.spT (.lf 54742567 81022882) (.lf 63126564 93598877))) (.spC (.spT (.lf 54689159 80665810) (.lf 63064977 93229536)) (.spT (.lf 54689159 80296289) (.lf 63064977 92860015)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_64_p1 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54635752 80000443) (.lf 63003390 92551900)) (.spT (.lf 54635752 79692810) (.lf 63003390 92244266))) (.spC (.spT (.lf 54389645 79384635) (.lf 63003390 91936091)) (.spT (.lf 54389645 79077001) (.lf 63003390 91628458)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_64_p2 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54389697 78831783) (.lf 63003450 91383251)) (.spT (.lf 54389697 78554912) (.lf 63003450 91106381))) (.spC (.spT (.lf 54389697 78278042) (.lf 63003450 90829510)) (.spT (.lf 54389697 78031934) (.lf 63003450 90583403)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_64_p3 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54416229 77810738) (.lf 63034183 90368329)) (.spT (.lf 54442799 77589158) (.lf 63064962 90152881))) (.spC (.spT (.lf 54442760 77373688) (.lf 63064917 89937402)) (.spT (.lf 54495979 77392230) (.lf 63126564 89721637)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_64_p4 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54520542 77173534) (.lf 63155017 89508498)) (.spT (.lf 54573810 76976367) (.lf 63216722 89323383))) (.spC (.spT (.lf 54600497 76784943) (.lf 63247634 89137997)) (.spT (.lf 54530167 76618466) (.lf 63309400 88983584)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_64_p5 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54556871 76426450) (.lf 63340403 88797623)) (.spT (.lf 54636827 76284548) (.lf 63433232 88673851))) (.spC (.spT (.lf 54663531 76092653) (.lf 63464236 88488011)) (.spT (.lf 54592865 75925524) (.lf 63526243 88332993)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_64_p6 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54646076 75788715) (.lf 63588161 88208278)) (.spT (.lf 54752911 75640117) (.lf 63712478 88083961))) (.spC (.spT (.lf 54779685 75509533) (.lf 63743633 87959461)) (.spT (.lf 54860007 75491339) (.lf 63837099 87834840)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_64_p7 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54940277 75348687) (.lf 63930504 87710249)) (.spT (.lf 54993982 75242864) (.lf 63992998 87616510))) (.spC (.spT (.lf 55074592 75224757) (.lf 64086798 87491371)) (.spT (.lf 55155308 75112856) (.lf 64180721 87397448)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_64 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 54796026 81380483) (.lf 63188211 93968759)) (.spT (.lf 54742567 81022882) (.lf 63126564 93598877))) (.spC (.spT (.lf 54689159 80665810) (.lf 63064977 93229536)) (.spT (.lf 54689159 80296289) (.lf 63064977 92860015)))) (.spC (.spC (.spT (.lf 54635752 80000443) (.lf 63003390 92551900)) (.spT (.lf 54635752 79692810) (.lf 63003390 92244266))) (.spC (.spT (.lf 54389645 79384635) (.lf 63003390 91936091)) (.spT (.lf 54389645 79077001) (.lf 63003390 91628458))))) (.spC (.spC (.spC (.spT (.lf 54389697 78831783) (.lf 63003450 91383251)) (.spT (.lf 54389697 78554912) (.lf 63003450 91106381))) (.spC (.spT (.lf 54389697 78278042) (.lf 63003450 90829510)) (.spT (.lf 54389697 78031934) (.lf 63003450 90583403)))) (.spC (.spC (.spT (.lf 54416229 77810738) (.lf 63034183 90368329)) (.spT (.lf 54442799 77589158) (.lf 63064962 90152881))) (.spC (.spT (.lf 54442760 77373688) (.lf 63064917 89937402)) (.spT (.lf 54495979 77392230) (.lf 63126564 89721637)))))) (.spC (.spC (.spC (.spC (.spT (.lf 54520542 77173534) (.lf 63155017 89508498)) (.spT (.lf 54573810 76976367) (.lf 63216722 89323383))) (.spC (.spT (.lf 54600497 76784943) (.lf 63247634 89137997)) (.spT (.lf 54530167 76618466) (.lf 63309400 88983584)))) (.spC (.spC (.spT (.lf 54556871 76426450) (.lf 63340403 88797623)) (.spT (.lf 54636827 76284548) (.lf 63433232 88673851))) (.spC (.spT (.lf 54663531 76092653) (.lf 63464236 88488011)) (.spT (.lf 54592865 75925524) (.lf 63526243 88332993))))) (.spC (.spC (.spC (.spT (.lf 54646076 75788715) (.lf 63588161 88208278)) (.spT (.lf 54752911 75640117) (.lf 63712478 88083961))) (.spC (.spT (.lf 54779685 75509533) (.lf 63743633 87959461)) (.spT (.lf 54860007 75491339) (.lf 63837099 87834840)))) (.spC (.spC (.spT (.lf 54940277 75348687) (.lf 63930504 87710249)) (.spT (.lf 54993982 75242864) (.lf 63992998 87616510))) (.spC (.spT (.lf 55074592 75224757) (.lf 64086798 87491371)) (.spT (.lf 55155308 75112856) (.lf 64180721 87397448))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B9_sub_64_p0 c4_B9_sub_64_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B9_sub_64_p2 c4_B9_sub_64_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B9_sub_64_p4 c4_B9_sub_64_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B9_sub_64_p6 c4_B9_sub_64_p7)))

private theorem c4_B9_sub_65_p0 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 97102995 144976284) (.lf 114029206 169920173)) (.spT (.lf 97102995 143974075) (.lf 114029206 168917963))) (.spC (.spT (.lf 97197823 143002204) (.lf 114140562 167970452)) (.spT (.lf 97292835 142140990) (.lf 114252137 167133645)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_65_p1 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 97434890 141323310) (.lf 114418954 166352456)) (.spT (.lf 97401468 140603298) (.lf 114642647 165681377))) (.spC (.spT (.lf 97816240 140386718) (.lf 114866778 165065127)) (.spT (.lf 97653077 139359054) (.lf 115203630 164559848)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_65_p2 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 97886995 139184530) (.lf 115479589 163994598)) (.spT (.lf 98174335 138659728) (.lf 115818570 163542624))) (.spC (.spT (.lf 98462143 138134143) (.lf 116158104 163089985)) (.spT (.lf 98750888 137720319) (.lf 116498744 162749346)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_65_p3 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 99038988 137762158) (.lf 116838622 162407805)) (.spT (.lf 99426616 137437051) (.lf 117295916 162179158))) (.spC (.spT (.lf 99815764 137110668) (.lf 117755003 161949614)) (.spT (.lf 99744652 136783011) (.lf 118215884 161719174)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_65 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 97102995 144976284) (.lf 114029206 169920173)) (.spT (.lf 97102995 143974075) (.lf 114029206 168917963))) (.spC (.spT (.lf 97197823 143002204) (.lf 114140562 167970452)) (.spT (.lf 97292835 142140990) (.lf 114252137 167133645)))) (.spC (.spC (.spT (.lf 97434890 141323310) (.lf 114418954 166352456)) (.spT (.lf 97401468 140603298) (.lf 114642647 165681377))) (.spC (.spT (.lf 97816240 140386718) (.lf 114866778 165065127)) (.spT (.lf 97653077 139359054) (.lf 115203630 164559848))))) (.spC (.spC (.spC (.spT (.lf 97886995 139184530) (.lf 115479589 163994598)) (.spT (.lf 98174335 138659728) (.lf 115818570 163542624))) (.spC (.spT (.lf 98462143 138134143) (.lf 116158104 163089985)) (.spT (.lf 98750888 137720319) (.lf 116498744 162749346)))) (.spC (.spC (.spT (.lf 99038988 137762158) (.lf 116838622 162407805)) (.spT (.lf 99426616 137437051) (.lf 117295916 162179158))) (.spC (.spT (.lf 99815764 137110668) (.lf 117755003 161949614)) (.spT (.lf 99744652 136783011) (.lf 118215884 161719174)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B9_sub_65_p0 c4_B9_sub_65_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B9_sub_65_p2 c4_B9_sub_65_p3))

private theorem c4_B9_sub_66_p0 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 181258023 270576283) (.lf 214824323 321764891)) (.spT (.lf 181790091 268114644) (.lf 215454923 318611892))) (.spC (.spT (.lf 182679654 266390367) (.lf 216509220 316288977)) (.spT (.lf 183930885 264141959) (.lf 217992160 314382340)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_66_p1 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 184997224 263198376) (.lf 219255969 312873556)) (.spT (.lf 186448183 262382211) (.lf 220975624 311583815))) (.spC (.spT (.lf 187911292 261559618) (.lf 222709679 310712340)) (.spT (.lf 189132138 260688377) (.lf 224676693 310275226)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_66 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 181258023 270576283) (.lf 214824323 321764891)) (.spT (.lf 181790091 268114644) (.lf 215454923 318611892))) (.spC (.spT (.lf 182679654 266390367) (.lf 216509220 316288977)) (.spT (.lf 183930885 264141959) (.lf 217992160 314382340)))) (.spC (.spC (.spT (.lf 184997224 263198376) (.lf 219255969 312873556)) (.spT (.lf 186448183 262382211) (.lf 220975624 311583815))) (.spC (.spT (.lf 187911292 261559618) (.lf 222709679 310712340)) (.spT (.lf 189132138 260688377) (.lf 224676693 310275226))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B9_sub_66_p0 c4_B9_sub_66_p1)

theorem c4_B9_sub_67 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 347024831 521384698) (.lf 413201660 623071044)) (.spT (.lf 350767256 515043939) (.lf 417657756 614563951))) (.spC (.spT (.lf 355913679 509863811) (.lf 423785590 609188559)) (.spT (.lf 364269104 508867952) (.lf 431726346 606680952)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_68 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 671369032 1018201391) (.lf 671369032 1018201391)) (.lf 793858994 1215115633)) (.spT (.lf 691725376 997737479) (.lf 819822667 1193085849))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_69 :
    evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1269166628 1957816901) (.lf 1269166628 1957816901)) (.lf 1694162792 2662262598)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 37630661 55736316) (.lf 37630661 55736316)) (.spC (.lf 37465775 55168375) (.lf 37465775 55168375))) (.spC (.spC (.lf 37338172 54639713) (.lf 37338172 54639713)) (.spC (.lf 37228889 54129728) (.lf 37228889 54129728)))) (.spC (.spC (.spC (.lf 37156317 53693232) (.lf 37156317 53693232)) (.spC (.lf 37047673 53258655) (.lf 37047673 53258655))) (.spC (.spC (.lf 37011176 52895659) (.lf 37011176 52895659)) (.spC (.lf 36939029 52498853) (.lf 36939029 52498853))))) (.spC (.spC (.spC (.spC (.lf 36922590 52162445) (.lf 36922590 52162445)) (.spC (.lf 36904570 51838089) (.spC (.lf 36886550 51766010) (.lf 36886550 51766010)))) (.spC (.spC (.spC (.lf 36886568 51604315) (.lf 36886568 51604315)) (.spC (.lf 36886568 51460227) (.spT (.lf 32563923 45390513) (.lf 36886568 51442216)))) (.spC (.spC (.spT (.lf 32419835 45174381) (.lf 36886568 51370172)) (.spT (.lf 32419835 45102337) (.lf 36886568 51298128))) (.spC (.spT (.lf 32419835 45030293) (.lf 36886568 51226083)) (.spT (.lf 32419835 44976260) (.lf 36886568 51172050)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32419820 44904781) (.lf 36886550 51100569)) (.spT (.lf 32419820 44832737) (.lf 36886550 51028525))) (.spC (.spT (.lf 32419820 44778704) (.lf 36886550 50974492)) (.spT (.lf 32435650 44721646) (.lf 36904561 50920459)))) (.spC (.spC (.spT (.lf 32435657 44649521) (.lf 36904570 50848335)) (.spT (.lf 32435657 44595462) (.lf 36904570 50794276))) (.spC (.spT (.lf 32435650 44541421) (.lf 36904561 50740234)) (.spT (.lf 32451495 44484307) (.lf 36922590 50686148))))) (.spC (.spC (.spC (.spT (.lf 32451480 44412424) (.lf 36922572 50614263)) (.spT (.lf 32467325 44373339) (.lf 36940601 50578206))) (.spC (.spT (.lf 32467333 44301179) (.lf 36940610 50506047)) (.spT (.lf 32483186 44262075) (.lf 36958647 50469972)))) (.spC (.spC (.spT (.lf 32483171 44208018) (.lf 36958630 50415913)) (.spT (.lf 32499031 44150848) (.lf 36976676 50361774))) (.spC (.spT (.lf 32499039 44096673) (.lf 36976685 50307600)) (.spT (.lf 32370397 44057530) (.lf 36994740 50271490)))))))) = true) ∧
    (evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 54796026 81380483) (.lf 63188211 93968759)) (.spT (.lf 54742567 81022882) (.lf 63126564 93598877))) (.spC (.spT (.lf 54689159 80665810) (.lf 63064977 93229536)) (.spT (.lf 54689159 80296289) (.lf 63064977 92860015)))) (.spC (.spC (.spT (.lf 54635752 80000443) (.lf 63003390 92551900)) (.spT (.lf 54635752 79692810) (.lf 63003390 92244266))) (.spC (.spT (.lf 54389645 79384635) (.lf 63003390 91936091)) (.spT (.lf 54389645 79077001) (.lf 63003390 91628458))))) (.spC (.spC (.spC (.spT (.lf 54389697 78831783) (.lf 63003450 91383251)) (.spT (.lf 54389697 78554912) (.lf 63003450 91106381))) (.spC (.spT (.lf 54389697 78278042) (.lf 63003450 90829510)) (.spT (.lf 54389697 78031934) (.lf 63003450 90583403)))) (.spC (.spC (.spT (.lf 54416229 77810738) (.lf 63034183 90368329)) (.spT (.lf 54442799 77589158) (.lf 63064962 90152881))) (.spC (.spT (.lf 54442760 77373688) (.lf 63064917 89937402)) (.spT (.lf 54495979 77392230) (.lf 63126564 89721637)))))) (.spC (.spC (.spC (.spC (.spT (.lf 54520542 77173534) (.lf 63155017 89508498)) (.spT (.lf 54573810 76976367) (.lf 63216722 89323383))) (.spC (.spT (.lf 54600497 76784943) (.lf 63247634 89137997)) (.spT (.lf 54530167 76618466) (.lf 63309400 88983584)))) (.spC (.spC (.spT (.lf 54556871 76426450) (.lf 63340403 88797623)) (.spT (.lf 54636827 76284548) (.lf 63433232 88673851))) (.spC (.spT (.lf 54663531 76092653) (.lf 63464236 88488011)) (.spT (.lf 54592865 75925524) (.lf 63526243 88332993))))) (.spC (.spC (.spC (.spT (.lf 54646076 75788715) (.lf 63588161 88208278)) (.spT (.lf 54752911 75640117) (.lf 63712478 88083961))) (.spC (.spT (.lf 54779685 75509533) (.lf 63743633 87959461)) (.spT (.lf 54860007 75491339) (.lf 63837099 87834840)))) (.spC (.spC (.spT (.lf 54940277 75348687) (.lf 63930504 87710249)) (.spT (.lf 54993982 75242864) (.lf 63992998 87616510))) (.spC (.spT (.lf 55074592 75224757) (.lf 64086798 87491371)) (.spT (.lf 55155308 75112856) (.lf 64180721 87397448))))))) = true) ∧
    (evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 97102995 144976284) (.lf 114029206 169920173)) (.spT (.lf 97102995 143974075) (.lf 114029206 168917963))) (.spC (.spT (.lf 97197823 143002204) (.lf 114140562 167970452)) (.spT (.lf 97292835 142140990) (.lf 114252137 167133645)))) (.spC (.spC (.spT (.lf 97434890 141323310) (.lf 114418954 166352456)) (.spT (.lf 97401468 140603298) (.lf 114642647 165681377))) (.spC (.spT (.lf 97816240 140386718) (.lf 114866778 165065127)) (.spT (.lf 97653077 139359054) (.lf 115203630 164559848))))) (.spC (.spC (.spC (.spT (.lf 97886995 139184530) (.lf 115479589 163994598)) (.spT (.lf 98174335 138659728) (.lf 115818570 163542624))) (.spC (.spT (.lf 98462143 138134143) (.lf 116158104 163089985)) (.spT (.lf 98750888 137720319) (.lf 116498744 162749346)))) (.spC (.spC (.spT (.lf 99038988 137762158) (.lf 116838622 162407805)) (.spT (.lf 99426616 137437051) (.lf 117295916 162179158))) (.spC (.spT (.lf 99815764 137110668) (.lf 117755003 161949614)) (.spT (.lf 99744652 136783011) (.lf 118215884 161719174)))))) = true) ∧
    (evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 181258023 270576283) (.lf 214824323 321764891)) (.spT (.lf 181790091 268114644) (.lf 215454923 318611892))) (.spC (.spT (.lf 182679654 266390367) (.lf 216509220 316288977)) (.spT (.lf 183930885 264141959) (.lf 217992160 314382340)))) (.spC (.spC (.spT (.lf 184997224 263198376) (.lf 219255969 312873556)) (.spT (.lf 186448183 262382211) (.lf 220975624 311583815))) (.spC (.spT (.lf 187911292 261559618) (.lf 222709679 310712340)) (.spT (.lf 189132138 260688377) (.lf 224676693 310275226))))) = true) ∧
    (evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 347024831 521384698) (.lf 413201660 623071044)) (.spT (.lf 350767256 515043939) (.lf 417657756 614563951))) (.spC (.spT (.lf 355913679 509863811) (.lf 423785590 609188559)) (.spT (.lf 364269104 508867952) (.lf 431726346 606680952)))) = true) ∧
    (evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 671369032 1018201391) (.lf 671369032 1018201391)) (.lf 793858994 1215115633)) (.spT (.lf 691725376 997737479) (.lf 819822667 1193085849))) = true) ∧
    (evalC4Tree fn4_B9_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1269166628 1957816901) (.lf 1269166628 1957816901)) (.lf 1694162792 2662262598)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B9_sub_63, c4_B9_sub_64, c4_B9_sub_65, c4_B9_sub_66, c4_B9_sub_67, c4_B9_sub_68, c4_B9_sub_69, c4_B9_bot_s1_2⟩
