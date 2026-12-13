-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:40:15.500386+00:00
-- url     : https://prove2.me/submissions/3f82d258-8597-42a4-bd39-64c4873dca57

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_75_p0 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17580065 17580065) (.lf 18428848 21411577)) (.spT (.lf 17539069 17539069) (.lf 18393064 21366846))) (.lf 28117147 32622651)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p1 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17498393 17498393) (.lf 18374963 21326076)) (.spT (.lf 17458035 17458035) (.lf 18330363 21281476))) (.lf 28034933 32504369)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p2 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17417990 17417990) (.lf 18285550 21234198)) (.spT (.lf 17378257 17378257) (.lf 18249975 21180836))) (.lf 27952793 32397528)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p3 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17338830 17338830) (.lf 18223229 21140001)) (.spT (.lf 17299707 17299707) (.lf 18187741 21086769))) (.lf 27884648 32293861)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p4 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17260885 17260885) (.lf 18161283 21051781)) (.spT (.lf 17222360 17222360) (.lf 18125915 20998729))) (.lf 27789860 32185408)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p5 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17184129 17184129) (.lf 18090547 20954230)) (.spT (.lf 17146189 17146189) (.lf 18055249 20918932))) (.lf 27735636 32085006)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p6 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17108537 17108537) (.lf 18028809 20872861)) (.spT (.lf 17071169 17071169) (.lf 17993631 20837683))) (.lf 27640981 32054815)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p7 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17034084 17034084) (.lf 17967312 20790975)) (.spT (.lf 16997277 16997277) (.lf 17940992 20747110))) (.lf 27573597 31963216)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p8 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16960745 16960745) (.lf 17905520 20709308)) (.spT (.lf 16924487 16924487) (.lf 17879278 20665572))) (.lf 27492192 31857312)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p9 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16888499 16888499) (.lf 17853122 20625547)) (.spT (.lf 16852778 16852778) (.lf 17818219 20590644))) (.lf 27513606 31755087)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p10 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16817321 16817321) (.lf 17792232 20550826)) (.spT (.lf 16782127 16782127) (.lf 17757414 20507303))) (.lf 27358345 31653260)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p11 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16747191 16747191) (.lf 17721424 20455271)) (.spT (.lf 16712512 16712512) (.lf 17704152 20420727))) (.lf 27366266 31647836)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p12 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16678087 16678087) (.lf 17669753 20381991)) (.spT (.lf 16643912 16643912) (.lf 17643908 20347530))) (.lf 27299778 31557606)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p13 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16609987 16609987) (.lf 17618041 20310188)) (.spT (.lf 16576308 16576308) (.lf 17583665 20267217))) (.lf 27233160 31467126)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p14 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16542872 16542872) (.lf 17549355 20227289)) (.spT (.lf 16509678 16509678) (.lf 17532200 20192980))) (.lf 27180022 31379613)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_75_p15 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16476722 16476722) (.lf 17506593 20158669)) (.spT (.lf 16444003 16444003) (.lf 17480936 20115908))) (.lf 27100548 31286936)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_75 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17580065 17580065) (.lf 18428848 21411577)) (.spT (.lf 17539069 17539069) (.lf 18393064 21366846))) (.lf 28117147 32622651)) (.spT (.spC (.spT (.lf 17498393 17498393) (.lf 18374963 21326076)) (.spT (.lf 17458035 17458035) (.lf 18330363 21281476))) (.lf 28034933 32504369))) (.spC (.spT (.spC (.spT (.lf 17417990 17417990) (.lf 18285550 21234198)) (.spT (.lf 17378257 17378257) (.lf 18249975 21180836))) (.lf 27952793 32397528)) (.spT (.spC (.spT (.lf 17338830 17338830) (.lf 18223229 21140001)) (.spT (.lf 17299707 17299707) (.lf 18187741 21086769))) (.lf 27884648 32293861)))) (.spC (.spC (.spT (.spC (.spT (.lf 17260885 17260885) (.lf 18161283 21051781)) (.spT (.lf 17222360 17222360) (.lf 18125915 20998729))) (.lf 27789860 32185408)) (.spT (.spC (.spT (.lf 17184129 17184129) (.lf 18090547 20954230)) (.spT (.lf 17146189 17146189) (.lf 18055249 20918932))) (.lf 27735636 32085006))) (.spC (.spT (.spC (.spT (.lf 17108537 17108537) (.lf 18028809 20872861)) (.spT (.lf 17071169 17071169) (.lf 17993631 20837683))) (.lf 27640981 32054815)) (.spT (.spC (.spT (.lf 17034084 17034084) (.lf 17967312 20790975)) (.spT (.lf 16997277 16997277) (.lf 17940992 20747110))) (.lf 27573597 31963216))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16960745 16960745) (.lf 17905520 20709308)) (.spT (.lf 16924487 16924487) (.lf 17879278 20665572))) (.lf 27492192 31857312)) (.spT (.spC (.spT (.lf 16888499 16888499) (.lf 17853122 20625547)) (.spT (.lf 16852778 16852778) (.lf 17818219 20590644))) (.lf 27513606 31755087))) (.spC (.spT (.spC (.spT (.lf 16817321 16817321) (.lf 17792232 20550826)) (.spT (.lf 16782127 16782127) (.lf 17757414 20507303))) (.lf 27358345 31653260)) (.spT (.spC (.spT (.lf 16747191 16747191) (.lf 17721424 20455271)) (.spT (.lf 16712512 16712512) (.lf 17704152 20420727))) (.lf 27366266 31647836)))) (.spC (.spC (.spT (.spC (.spT (.lf 16678087 16678087) (.lf 17669753 20381991)) (.spT (.lf 16643912 16643912) (.lf 17643908 20347530))) (.lf 27299778 31557606)) (.spT (.spC (.spT (.lf 16609987 16609987) (.lf 17618041 20310188)) (.spT (.lf 16576308 16576308) (.lf 17583665 20267217))) (.lf 27233160 31467126))) (.spC (.spT (.spC (.spT (.lf 16542872 16542872) (.lf 17549355 20227289)) (.spT (.lf 16509678 16509678) (.lf 17532200 20192980))) (.lf 27180022 31379613)) (.spT (.spC (.spT (.lf 16476722 16476722) (.lf 17506593 20158669)) (.spT (.lf 16444003 16444003) (.lf 17480936 20115908))) (.lf 27100548 31286936)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217647307669093822930408701952, 0, true⟩) (by decide +kernel) c4_B3_sub_75_p0 c4_B3_sub_75_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B3_sub_75_p2 c4_B3_sub_75_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B3_sub_75_p4 c4_B3_sub_75_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B3_sub_75_p6 c4_B3_sub_75_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B3_sub_75_p8 c4_B3_sub_75_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B3_sub_75_p10 c4_B3_sub_75_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B3_sub_75_p12 c4_B3_sub_75_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B3_sub_75_p14 c4_B3_sub_75_p15))))

private theorem c4_B3_sub_76_p0 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16411519 16411519) (.lf 17446442 20076387)) (.spT (.lf 16379266 16379266) (.lf 17420898 20050843))) (.lf 27048356 31200315)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p1 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16347242 16347242) (.lf 17395437 20005483)) (.spT (.lf 16315446 16315446) (.lf 17369956 19971508))) (.lf 27025829 31110800)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p2 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16283875 16283875) (.lf 17343547 19933733)) (.spT (.lf 16252527 16252527) (.lf 17318191 19899925))) (.lf 26959919 31064707)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p3 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16221400 16221400) (.lf 17292835 19862840)) (.spT (.lf 16190491 16190491) (.lf 17267529 19829098))) (.lf 26950504 30988966)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p4 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16159798 16159798) (.lf 17234048 19791897)) (.spT (.lf 16129321 16129321) (.lf 17217218 19758237))) (.lf 26885115 30943538)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p5 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16099055 16099055) (.lf 17190947 19729686)) (.spT (.lf 16069000 16069000) (.lf 17165814 19687797))) (.lf 26832682 30868081)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p6 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16039153 16039153) (.lf 17132307 19659738)) (.spT (.lf 16009513 16009513) (.lf 17115593 19626309))) (.lf 26810139 30779327)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p7 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15980077 15980077) (.lf 17089304 19589549)) (.spT (.lf 15950843 15950843) (.lf 17064344 19556269))) (.lf 26800639 30704165)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p8 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15921810 15921810) (.lf 17039249 19519679)) (.spT (.lf 15892976 15892976) (.lf 17022642 19486464))) (.lf 26748185 30629148)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p9 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15864339 15864339) (.lf 16989427 19458199)) (.spT (.lf 15835897 15835897) (.lf 16972852 19425049))) (.lf 26695993 30554279)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p10 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15807648 15807648) (.lf 16948070 19396917)) (.spT (.lf 15779591 15779591) (.lf 16923256 19363832))) (.lf 26644005 30479660)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p11 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15751723 15751723) (.lf 16898490 19327454)) (.spT (.lf 15724044 15724044) (.lf 16881980 19302689))) (.lf 26592017 30405083)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p12 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15696551 15696551) (.lf 16857214 19272277)) (.spT (.lf 15669242 15669242) (.lf 16840735 19239321))) (.lf 26540028 30415442)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p13 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15642117 15642117) (.lf 16805231 19202957)) (.spT (.lf 15615172 15615172) (.lf 16788867 19178411))) (.lf 26488242 30340990)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p14 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15588408 15588408) (.lf 16772504 19144742)) (.spT (.lf 15561821 15561821) (.lf 16739841 19112079))) (.lf 26521121 30277417)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_76_p15 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15535411 15535411) (.lf 16723477 19089905)) (.spT (.lf 15509176 15509176) (.lf 16699028 19057306))) (.lf 26469372 30192708)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_76 :
    evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16411519 16411519) (.lf 17446442 20076387)) (.spT (.lf 16379266 16379266) (.lf 17420898 20050843))) (.lf 27048356 31200315)) (.spT (.spC (.spT (.lf 16347242 16347242) (.lf 17395437 20005483)) (.spT (.lf 16315446 16315446) (.lf 17369956 19971508))) (.lf 27025829 31110800))) (.spC (.spT (.spC (.spT (.lf 16283875 16283875) (.lf 17343547 19933733)) (.spT (.lf 16252527 16252527) (.lf 17318191 19899925))) (.lf 26959919 31064707)) (.spT (.spC (.spT (.lf 16221400 16221400) (.lf 17292835 19862840)) (.spT (.lf 16190491 16190491) (.lf 17267529 19829098))) (.lf 26950504 30988966)))) (.spC (.spC (.spT (.spC (.spT (.lf 16159798 16159798) (.lf 17234048 19791897)) (.spT (.lf 16129321 16129321) (.lf 17217218 19758237))) (.lf 26885115 30943538)) (.spT (.spC (.spT (.lf 16099055 16099055) (.lf 17190947 19729686)) (.spT (.lf 16069000 16069000) (.lf 17165814 19687797))) (.lf 26832682 30868081))) (.spC (.spT (.spC (.spT (.lf 16039153 16039153) (.lf 17132307 19659738)) (.spT (.lf 16009513 16009513) (.lf 17115593 19626309))) (.lf 26810139 30779327)) (.spT (.spC (.spT (.lf 15980077 15980077) (.lf 17089304 19589549)) (.spT (.lf 15950843 15950843) (.lf 17064344 19556269))) (.lf 26800639 30704165))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15921810 15921810) (.lf 17039249 19519679)) (.spT (.lf 15892976 15892976) (.lf 17022642 19486464))) (.lf 26748185 30629148)) (.spT (.spC (.spT (.lf 15864339 15864339) (.lf 16989427 19458199)) (.spT (.lf 15835897 15835897) (.lf 16972852 19425049))) (.lf 26695993 30554279))) (.spC (.spT (.spC (.spT (.lf 15807648 15807648) (.lf 16948070 19396917)) (.spT (.lf 15779591 15779591) (.lf 16923256 19363832))) (.lf 26644005 30479660)) (.spT (.spC (.spT (.lf 15751723 15751723) (.lf 16898490 19327454)) (.spT (.lf 15724044 15724044) (.lf 16881980 19302689))) (.lf 26592017 30405083)))) (.spC (.spC (.spT (.spC (.spT (.lf 15696551 15696551) (.lf 16857214 19272277)) (.spT (.lf 15669242 15669242) (.lf 16840735 19239321))) (.lf 26540028 30415442)) (.spT (.spC (.spT (.lf 15642117 15642117) (.lf 16805231 19202957)) (.spT (.lf 15615172 15615172) (.lf 16788867 19178411))) (.lf 26488242 30340990))) (.spC (.spT (.spC (.spT (.lf 15588408 15588408) (.lf 16772504 19144742)) (.spT (.lf 15561821 15561821) (.lf 16739841 19112079))) (.lf 26521121 30277417)) (.spT (.spC (.spT (.lf 15535411 15535411) (.lf 16723477 19089905)) (.spT (.lf 15509176 15509176) (.lf 16699028 19057306))) (.lf 26469372 30192708)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B3_sub_76_p0 c4_B3_sub_76_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B3_sub_76_p2 c4_B3_sub_76_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B3_sub_76_p4 c4_B3_sub_76_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B3_sub_76_p6 c4_B3_sub_76_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B3_sub_76_p8 c4_B3_sub_76_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B3_sub_76_p10 c4_B3_sub_76_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B3_sub_76_p12 c4_B3_sub_76_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B3_sub_76_p14 c4_B3_sub_76_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17580065 17580065) (.lf 18428848 21411577)) (.spT (.lf 17539069 17539069) (.lf 18393064 21366846))) (.lf 28117147 32622651)) (.spT (.spC (.spT (.lf 17498393 17498393) (.lf 18374963 21326076)) (.spT (.lf 17458035 17458035) (.lf 18330363 21281476))) (.lf 28034933 32504369))) (.spC (.spT (.spC (.spT (.lf 17417990 17417990) (.lf 18285550 21234198)) (.spT (.lf 17378257 17378257) (.lf 18249975 21180836))) (.lf 27952793 32397528)) (.spT (.spC (.spT (.lf 17338830 17338830) (.lf 18223229 21140001)) (.spT (.lf 17299707 17299707) (.lf 18187741 21086769))) (.lf 27884648 32293861)))) (.spC (.spC (.spT (.spC (.spT (.lf 17260885 17260885) (.lf 18161283 21051781)) (.spT (.lf 17222360 17222360) (.lf 18125915 20998729))) (.lf 27789860 32185408)) (.spT (.spC (.spT (.lf 17184129 17184129) (.lf 18090547 20954230)) (.spT (.lf 17146189 17146189) (.lf 18055249 20918932))) (.lf 27735636 32085006))) (.spC (.spT (.spC (.spT (.lf 17108537 17108537) (.lf 18028809 20872861)) (.spT (.lf 17071169 17071169) (.lf 17993631 20837683))) (.lf 27640981 32054815)) (.spT (.spC (.spT (.lf 17034084 17034084) (.lf 17967312 20790975)) (.spT (.lf 16997277 16997277) (.lf 17940992 20747110))) (.lf 27573597 31963216))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16960745 16960745) (.lf 17905520 20709308)) (.spT (.lf 16924487 16924487) (.lf 17879278 20665572))) (.lf 27492192 31857312)) (.spT (.spC (.spT (.lf 16888499 16888499) (.lf 17853122 20625547)) (.spT (.lf 16852778 16852778) (.lf 17818219 20590644))) (.lf 27513606 31755087))) (.spC (.spT (.spC (.spT (.lf 16817321 16817321) (.lf 17792232 20550826)) (.spT (.lf 16782127 16782127) (.lf 17757414 20507303))) (.lf 27358345 31653260)) (.spT (.spC (.spT (.lf 16747191 16747191) (.lf 17721424 20455271)) (.spT (.lf 16712512 16712512) (.lf 17704152 20420727))) (.lf 27366266 31647836)))) (.spC (.spC (.spT (.spC (.spT (.lf 16678087 16678087) (.lf 17669753 20381991)) (.spT (.lf 16643912 16643912) (.lf 17643908 20347530))) (.lf 27299778 31557606)) (.spT (.spC (.spT (.lf 16609987 16609987) (.lf 17618041 20310188)) (.spT (.lf 16576308 16576308) (.lf 17583665 20267217))) (.lf 27233160 31467126))) (.spC (.spT (.spC (.spT (.lf 16542872 16542872) (.lf 17549355 20227289)) (.spT (.lf 16509678 16509678) (.lf 17532200 20192980))) (.lf 27180022 31379613)) (.spT (.spC (.spT (.lf 16476722 16476722) (.lf 17506593 20158669)) (.spT (.lf 16444003 16444003) (.lf 17480936 20115908))) (.lf 27100548 31286936)))))) = true) ∧
    (evalC4Tree fn4_B3_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16411519 16411519) (.lf 17446442 20076387)) (.spT (.lf 16379266 16379266) (.lf 17420898 20050843))) (.lf 27048356 31200315)) (.spT (.spC (.spT (.lf 16347242 16347242) (.lf 17395437 20005483)) (.spT (.lf 16315446 16315446) (.lf 17369956 19971508))) (.lf 27025829 31110800))) (.spC (.spT (.spC (.spT (.lf 16283875 16283875) (.lf 17343547 19933733)) (.spT (.lf 16252527 16252527) (.lf 17318191 19899925))) (.lf 26959919 31064707)) (.spT (.spC (.spT (.lf 16221400 16221400) (.lf 17292835 19862840)) (.spT (.lf 16190491 16190491) (.lf 17267529 19829098))) (.lf 26950504 30988966)))) (.spC (.spC (.spT (.spC (.spT (.lf 16159798 16159798) (.lf 17234048 19791897)) (.spT (.lf 16129321 16129321) (.lf 17217218 19758237))) (.lf 26885115 30943538)) (.spT (.spC (.spT (.lf 16099055 16099055) (.lf 17190947 19729686)) (.spT (.lf 16069000 16069000) (.lf 17165814 19687797))) (.lf 26832682 30868081))) (.spC (.spT (.spC (.spT (.lf 16039153 16039153) (.lf 17132307 19659738)) (.spT (.lf 16009513 16009513) (.lf 17115593 19626309))) (.lf 26810139 30779327)) (.spT (.spC (.spT (.lf 15980077 15980077) (.lf 17089304 19589549)) (.spT (.lf 15950843 15950843) (.lf 17064344 19556269))) (.lf 26800639 30704165))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15921810 15921810) (.lf 17039249 19519679)) (.spT (.lf 15892976 15892976) (.lf 17022642 19486464))) (.lf 26748185 30629148)) (.spT (.spC (.spT (.lf 15864339 15864339) (.lf 16989427 19458199)) (.spT (.lf 15835897 15835897) (.lf 16972852 19425049))) (.lf 26695993 30554279))) (.spC (.spT (.spC (.spT (.lf 15807648 15807648) (.lf 16948070 19396917)) (.spT (.lf 15779591 15779591) (.lf 16923256 19363832))) (.lf 26644005 30479660)) (.spT (.spC (.spT (.lf 15751723 15751723) (.lf 16898490 19327454)) (.spT (.lf 15724044 15724044) (.lf 16881980 19302689))) (.lf 26592017 30405083)))) (.spC (.spC (.spT (.spC (.spT (.lf 15696551 15696551) (.lf 16857214 19272277)) (.spT (.lf 15669242 15669242) (.lf 16840735 19239321))) (.lf 26540028 30415442)) (.spT (.spC (.spT (.lf 15642117 15642117) (.lf 16805231 19202957)) (.spT (.lf 15615172 15615172) (.lf 16788867 19178411))) (.lf 26488242 30340990))) (.spC (.spT (.spC (.spT (.lf 15588408 15588408) (.lf 16772504 19144742)) (.spT (.lf 15561821 15561821) (.lf 16739841 19112079))) (.lf 26521121 30277417)) (.spT (.spC (.spT (.lf 15535411 15535411) (.lf 16723477 19089905)) (.spT (.lf 15509176 15509176) (.lf 16699028 19057306))) (.lf 26469372 30192708)))))) = true) :=
  ⟨c4_B3_sub_75, c4_B3_sub_76⟩
