-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:33:42.609762+00:00
-- url     : https://prove2.me/submissions/ec1aef7d-e226-43f0-b194-9c8746fb0855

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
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

private theorem c4_B12_sub_62_p0 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35748657 55973701) (.lf 35748657 55973701)) (.spC (.lf 35644128 55416217) (.lf 35644128 55416217))) (.spC (.spC (.lf 35522484 54860362) (.lf 35522484 54860362)) (.spC (.lf 35435886 54340774) (.lf 35435886 54340774)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_62_p1 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35367415 53860062) (.lf 35367415 53860062)) (.spC (.lf 35298406 53411500) (.lf 35298406 53411500))) (.spC (.spC (.lf 35263901 52997577) (.lf 35263901 52997577)) (.spC (.lf 35229497 52584731) (.lf 35229497 52584731)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_62_p2 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35229866 52244481) (.lf 35229866 52244481)) (.spC (.lf 35195496 51900775) (.lf 35195496 51900775))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_62_p3 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35195496 51591439) (.lf 35195496 51591439)) (.spC (.lf 35229866 51282104) (.spC (.lf 35229866 51213296) (.lf 35229866 51213296)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_62_p4 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35229799 51075846) (.lf 35229799 51075846)) (.spC (.lf 35247001 50938230) (.lf 35247001 50903809))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_62_p5 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30993958 44653277) (.lf 35264237 50852068)) (.spT (.lf 30993958 44584401) (.lf 35264237 50783193))) (.spC (.spT (.lf 31009092 44512507) (.lf 35281456 50714326)) (.spT (.lf 31009092 44460826) (.lf 35281456 50662644)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_62_p6 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31024226 44388789) (.lf 35298675 50593634)) (.spT (.lf 31024226 44337082) (.lf 35298675 50541927))) (.spC (.spT (.lf 30970398 44265118) (.lf 35315910 50472992)) (.spT (.lf 31039374 44213385) (.lf 35315910 50421260)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_62_p7 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31054523 44158598) (.lf 35333146 50369502)) (.spT (.lf 31069686 44103808) (.lf 35350398 50317745))) (.spC (.spT (.lf 30946724 44048927) (.lf 35367685 50265903)) (.spT (.lf 31015802 44048927) (.lf 35367685 50196826)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_62 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 35748657 55973701) (.lf 35748657 55973701)) (.spC (.lf 35644128 55416217) (.lf 35644128 55416217))) (.spC (.spC (.lf 35522484 54860362) (.lf 35522484 54860362)) (.spC (.lf 35435886 54340774) (.lf 35435886 54340774)))) (.spC (.spC (.spC (.lf 35367415 53860062) (.lf 35367415 53860062)) (.spC (.lf 35298406 53411500) (.lf 35298406 53411500))) (.spC (.spC (.lf 35263901 52997577) (.lf 35263901 52997577)) (.spC (.lf 35229497 52584731) (.lf 35229497 52584731))))) (.spC (.spC (.spC (.spC (.lf 35229866 52244481) (.lf 35229866 52244481)) (.spC (.lf 35195496 51900775) (.lf 35195496 51900775))) (.spC (.spC (.lf 35195496 51591439) (.lf 35195496 51591439)) (.spC (.lf 35229866 51282104) (.spC (.lf 35229866 51213296) (.lf 35229866 51213296))))) (.spC (.spC (.spC (.spC (.lf 35229799 51075846) (.lf 35229799 51075846)) (.spC (.lf 35247001 50938230) (.lf 35247001 50903809))) (.spC (.spC (.spT (.lf 30993958 44653277) (.lf 35264237 50852068)) (.spT (.lf 30993958 44584401) (.lf 35264237 50783193))) (.spC (.spT (.lf 31009092 44512507) (.lf 35281456 50714326)) (.spT (.lf 31009092 44460826) (.lf 35281456 50662644))))) (.spC (.spC (.spC (.spT (.lf 31024226 44388789) (.lf 35298675 50593634)) (.spT (.lf 31024226 44337082) (.lf 35298675 50541927))) (.spC (.spT (.lf 30970398 44265118) (.lf 35315910 50472992)) (.spT (.lf 31039374 44213385) (.lf 35315910 50421260)))) (.spC (.spC (.spT (.lf 31054523 44158598) (.lf 35333146 50369502)) (.spT (.lf 31069686 44103808) (.lf 35350398 50317745))) (.spC (.spT (.lf 30946724 44048927) (.lf 35367685 50265903)) (.spT (.lf 31015802 44048927) (.lf 35367685 50196826)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B12_sub_62_p0 c4_B12_sub_62_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B12_sub_62_p2 c4_B12_sub_62_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B12_sub_62_p4 c4_B12_sub_62_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B12_sub_62_p6 c4_B12_sub_62_p7))))

private theorem c4_B12_sub_63_p0 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52073601 81747054) (.lf 60048837 94413605)) (.spT (.lf 52073601 81365885) (.lf 60048837 94032436))) (.spC (.spT (.lf 52022748 80997156) (.lf 59990196 93651338)) (.spT (.lf 51997359 80622721) (.lf 59960918 93270727)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_63_p1 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51997408 80271775) (.lf 59960975 92919793)) (.spT (.lf 51997408 79920441) (.lf 59960975 92568459))) (.spC (.spT (.lf 51997408 79627663) (.lf 59960975 92275681)) (.spT (.lf 51997408 79305607) (.lf 59960975 91953625)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_63_p2 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51997259 79014237) (.lf 59960804 91662219)) (.spT (.lf 51579137 78738385) (.lf 60019359 91398719))) (.spC (.spT (.lf 51579186 78445195) (.lf 60019416 91105541)) (.spT (.lf 51813637 78386583) (.lf 60019416 90812477)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_63_p3 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51864236 78139539) (.lf 60078029 90577568)) (.spT (.lf 51679976 77657803) (.lf 60136699 90342888))) (.spC (.spT (.lf 51914885 77657803) (.lf 60136699 90107979)) (.spT (.lf 51730494 77410494) (.lf 60195484 89872840)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_63_p4 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51779489 77195495) (.lf 60252496 89669645)) (.spT (.lf 51830055 76947952) (.lf 60311336 89434284))) (.spC (.spT (.lf 51855387 76765156) (.lf 60340814 89257590)) (.spT (.lf 52024020 76664575) (.lf 60399770 89051246)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_63_p5 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52074850 76475289) (.lf 60458783 88874063)) (.spT (.lf 52032912 76279906) (.lf 60547389 88696851))) (.spC (.spT (.lf 52202147 76208755) (.lf 60606575 88519466)) (.spT (.lf 52253126 76048768) (.lf 60665761 88371500)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_63_p6 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52210067 75764768) (.lf 60753533 88223989)) (.spT (.lf 52286584 75687266) (.lf 60842571 88045913))) (.spC (.spT (.lf 52397220 75556050) (.lf 60902103 87926789)) (.spT (.lf 52414487 75389079) (.lf 60991403 87777957)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_63_p7 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52491429 75310980) (.lf 61080935 87658396)) (.spT (.lf 52594051 75197279) (.lf 61200351 87568834))) (.spC (.spT (.lf 52645363 75095677) (.lf 61260058 87419478)) (.spT (.lf 52748286 74951818) (.lf 61379824 87299712)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_63 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 52073601 81747054) (.lf 60048837 94413605)) (.spT (.lf 52073601 81365885) (.lf 60048837 94032436))) (.spC (.spT (.lf 52022748 80997156) (.lf 59990196 93651338)) (.spT (.lf 51997359 80622721) (.lf 59960918 93270727)))) (.spC (.spC (.spT (.lf 51997408 80271775) (.lf 59960975 92919793)) (.spT (.lf 51997408 79920441) (.lf 59960975 92568459))) (.spC (.spT (.lf 51997408 79627663) (.lf 59960975 92275681)) (.spT (.lf 51997408 79305607) (.lf 59960975 91953625))))) (.spC (.spC (.spC (.spT (.lf 51997259 79014237) (.lf 59960804 91662219)) (.spT (.lf 51579137 78738385) (.lf 60019359 91398719))) (.spC (.spT (.lf 51579186 78445195) (.lf 60019416 91105541)) (.spT (.lf 51813637 78386583) (.lf 60019416 90812477)))) (.spC (.spC (.spT (.lf 51864236 78139539) (.lf 60078029 90577568)) (.spT (.lf 51679976 77657803) (.lf 60136699 90342888))) (.spC (.spT (.lf 51914885 77657803) (.lf 60136699 90107979)) (.spT (.lf 51730494 77410494) (.lf 60195484 89872840)))))) (.spC (.spC (.spC (.spC (.spT (.lf 51779489 77195495) (.lf 60252496 89669645)) (.spT (.lf 51830055 76947952) (.lf 60311336 89434284))) (.spC (.spT (.lf 51855387 76765156) (.lf 60340814 89257590)) (.spT (.lf 52024020 76664575) (.lf 60399770 89051246)))) (.spC (.spC (.spT (.lf 52074850 76475289) (.lf 60458783 88874063)) (.spT (.lf 52032912 76279906) (.lf 60547389 88696851))) (.spC (.spT (.lf 52202147 76208755) (.lf 60606575 88519466)) (.spT (.lf 52253126 76048768) (.lf 60665761 88371500))))) (.spC (.spC (.spC (.spT (.lf 52210067 75764768) (.lf 60753533 88223989)) (.spT (.lf 52286584 75687266) (.lf 60842571 88045913))) (.spC (.spT (.lf 52397220 75556050) (.lf 60902103 87926789)) (.spT (.lf 52414487 75389079) (.lf 60991403 87777957)))) (.spC (.spC (.spT (.lf 52491429 75310980) (.lf 61080935 87658396)) (.spT (.lf 52594051 75197279) (.lf 61200351 87568834))) (.spC (.spT (.lf 52645363 75095677) (.lf 61260058 87419478)) (.spT (.lf 52748286 74951818) (.lf 61379824 87299712))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B12_sub_63_p0 c4_B12_sub_63_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B12_sub_63_p2 c4_B12_sub_63_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B12_sub_63_p4 c4_B12_sub_63_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B12_sub_63_p6 c4_B12_sub_63_p7)))

private theorem c4_B12_sub_64_p0 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92366884 145359459) (.lf 108467534 170781538)) (.spT (.lf 92366884 144194281) (.lf 108467534 169616359))) (.spC (.spT (.lf 92456910 143217210) (.lf 108573252 168664066)) (.spT (.lf 92637666 142212270) (.lf 108785516 167708876)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_64_p1 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92817366 141370438) (.lf 108996540 166916502)) (.spT (.lf 92998827 141321327) (.lf 109209632 166064134))) (.spC (.spT (.lf 93271019 140662177) (.lf 109529269 165477402)) (.spT (.lf 93499177 139904859) (.lf 109797198 164780787)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_64_p2 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 93770525 139238134) (.lf 110115845 164186255)) (.spT (.lf 93614378 138626173) (.lf 110439082 163647528))) (.spC (.spT (.lf 93934618 138540998) (.lf 110816877 163215068)) (.spT (.lf 94302268 138010701) (.lf 111250602 162781343)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_64_p3 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 94670862 137532013) (.lf 111685441 162399474)) (.spT (.lf 95041393 137161481) (.lf 112122566 162126271))) (.spC (.spT (.lf 95413378 137174334) (.lf 112561405 161797142)) (.spT (.lf 95786816 136802617) (.lf 113001958 161521796)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_64 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 92366884 145359459) (.lf 108467534 170781538)) (.spT (.lf 92366884 144194281) (.lf 108467534 169616359))) (.spC (.spT (.lf 92456910 143217210) (.lf 108573252 168664066)) (.spT (.lf 92637666 142212270) (.lf 108785516 167708876)))) (.spC (.spC (.spT (.lf 92817366 141370438) (.lf 108996540 166916502)) (.spT (.lf 92998827 141321327) (.lf 109209632 166064134))) (.spC (.spT (.lf 93271019 140662177) (.lf 109529269 165477402)) (.spT (.lf 93499177 139904859) (.lf 109797198 164780787))))) (.spC (.spC (.spC (.spT (.lf 93770525 139238134) (.lf 110115845 164186255)) (.spT (.lf 93614378 138626173) (.lf 110439082 163647528))) (.spC (.spT (.lf 93934618 138540998) (.lf 110816877 163215068)) (.spT (.lf 94302268 138010701) (.lf 111250602 162781343)))) (.spC (.spC (.spT (.lf 94670862 137532013) (.lf 111685441 162399474)) (.spT (.lf 95041393 137161481) (.lf 112122566 162126271))) (.spC (.spT (.lf 95413378 137174334) (.lf 112561405 161797142)) (.spT (.lf 95786816 136802617) (.lf 113001958 161521796)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B12_sub_64_p0 c4_B12_sub_64_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B12_sub_64_p2 c4_B12_sub_64_p3))

private theorem c4_B12_sub_65_p0 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 172408649 272104500) (.lf 204336176 323188544)) (.spT (.lf 173083438 269106999) (.lf 205135926 319589668))) (.spC (.spT (.lf 174102250 266792398) (.lf 206343408 317169206)) (.spT (.lf 175124377 265289966) (.lf 207554817 314746387)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_65_p1 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 176562530 263245285) (.lf 209259295 313107852)) (.spT (.lf 177621050 262218806) (.lf 211002268 311672462))) (.spC (.spT (.lf 179430257 261623604) (.lf 212658083 310634646)) (.spT (.lf 181192833 260306567) (.lf 214747062 309799054)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_65 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 172408649 272104500) (.lf 204336176 323188544)) (.spT (.lf 173083438 269106999) (.lf 205135926 319589668))) (.spC (.spT (.lf 174102250 266792398) (.lf 206343408 317169206)) (.spT (.lf 175124377 265289966) (.lf 207554817 314746387)))) (.spC (.spC (.spT (.lf 176562530 263245285) (.lf 209259295 313107852)) (.spT (.lf 177621050 262218806) (.lf 211002268 311672462))) (.spC (.spT (.lf 179430257 261623604) (.lf 212658083 310634646)) (.spT (.lf 181192833 260306567) (.lf 214747062 309799054))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B12_sub_65_p0 c4_B12_sub_65_p1)

theorem c4_B12_sub_66 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 330251689 523976462) (.lf 393229918 625356050)) (.spT (.lf 334914066 515862481) (.lf 397856153 616103582))) (.spC (.spT (.lf 340052342 510174227) (.lf 404899533 609817471)) (.spT (.lf 346411589 507548022) (.lf 412471473 605832240)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_67 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 638290614 1020362289) (.lf 756492580 1218350581)) (.spT (.lf 661086708 998516033) (.lf 783510172 1191332989))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_68 :
    evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1212897312 1952596240) (.lf 1212897312 1952596240)) (.lf 1619050999 2664756130)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 35748657 55973701) (.lf 35748657 55973701)) (.spC (.lf 35644128 55416217) (.lf 35644128 55416217))) (.spC (.spC (.lf 35522484 54860362) (.lf 35522484 54860362)) (.spC (.lf 35435886 54340774) (.lf 35435886 54340774)))) (.spC (.spC (.spC (.lf 35367415 53860062) (.lf 35367415 53860062)) (.spC (.lf 35298406 53411500) (.lf 35298406 53411500))) (.spC (.spC (.lf 35263901 52997577) (.lf 35263901 52997577)) (.spC (.lf 35229497 52584731) (.lf 35229497 52584731))))) (.spC (.spC (.spC (.spC (.lf 35229866 52244481) (.lf 35229866 52244481)) (.spC (.lf 35195496 51900775) (.lf 35195496 51900775))) (.spC (.spC (.lf 35195496 51591439) (.lf 35195496 51591439)) (.spC (.lf 35229866 51282104) (.spC (.lf 35229866 51213296) (.lf 35229866 51213296))))) (.spC (.spC (.spC (.spC (.lf 35229799 51075846) (.lf 35229799 51075846)) (.spC (.lf 35247001 50938230) (.lf 35247001 50903809))) (.spC (.spC (.spT (.lf 30993958 44653277) (.lf 35264237 50852068)) (.spT (.lf 30993958 44584401) (.lf 35264237 50783193))) (.spC (.spT (.lf 31009092 44512507) (.lf 35281456 50714326)) (.spT (.lf 31009092 44460826) (.lf 35281456 50662644))))) (.spC (.spC (.spC (.spT (.lf 31024226 44388789) (.lf 35298675 50593634)) (.spT (.lf 31024226 44337082) (.lf 35298675 50541927))) (.spC (.spT (.lf 30970398 44265118) (.lf 35315910 50472992)) (.spT (.lf 31039374 44213385) (.lf 35315910 50421260)))) (.spC (.spC (.spT (.lf 31054523 44158598) (.lf 35333146 50369502)) (.spT (.lf 31069686 44103808) (.lf 35350398 50317745))) (.spC (.spT (.lf 30946724 44048927) (.lf 35367685 50265903)) (.spT (.lf 31015802 44048927) (.lf 35367685 50196826)))))))) = true) ∧
    (evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 52073601 81747054) (.lf 60048837 94413605)) (.spT (.lf 52073601 81365885) (.lf 60048837 94032436))) (.spC (.spT (.lf 52022748 80997156) (.lf 59990196 93651338)) (.spT (.lf 51997359 80622721) (.lf 59960918 93270727)))) (.spC (.spC (.spT (.lf 51997408 80271775) (.lf 59960975 92919793)) (.spT (.lf 51997408 79920441) (.lf 59960975 92568459))) (.spC (.spT (.lf 51997408 79627663) (.lf 59960975 92275681)) (.spT (.lf 51997408 79305607) (.lf 59960975 91953625))))) (.spC (.spC (.spC (.spT (.lf 51997259 79014237) (.lf 59960804 91662219)) (.spT (.lf 51579137 78738385) (.lf 60019359 91398719))) (.spC (.spT (.lf 51579186 78445195) (.lf 60019416 91105541)) (.spT (.lf 51813637 78386583) (.lf 60019416 90812477)))) (.spC (.spC (.spT (.lf 51864236 78139539) (.lf 60078029 90577568)) (.spT (.lf 51679976 77657803) (.lf 60136699 90342888))) (.spC (.spT (.lf 51914885 77657803) (.lf 60136699 90107979)) (.spT (.lf 51730494 77410494) (.lf 60195484 89872840)))))) (.spC (.spC (.spC (.spC (.spT (.lf 51779489 77195495) (.lf 60252496 89669645)) (.spT (.lf 51830055 76947952) (.lf 60311336 89434284))) (.spC (.spT (.lf 51855387 76765156) (.lf 60340814 89257590)) (.spT (.lf 52024020 76664575) (.lf 60399770 89051246)))) (.spC (.spC (.spT (.lf 52074850 76475289) (.lf 60458783 88874063)) (.spT (.lf 52032912 76279906) (.lf 60547389 88696851))) (.spC (.spT (.lf 52202147 76208755) (.lf 60606575 88519466)) (.spT (.lf 52253126 76048768) (.lf 60665761 88371500))))) (.spC (.spC (.spC (.spT (.lf 52210067 75764768) (.lf 60753533 88223989)) (.spT (.lf 52286584 75687266) (.lf 60842571 88045913))) (.spC (.spT (.lf 52397220 75556050) (.lf 60902103 87926789)) (.spT (.lf 52414487 75389079) (.lf 60991403 87777957)))) (.spC (.spC (.spT (.lf 52491429 75310980) (.lf 61080935 87658396)) (.spT (.lf 52594051 75197279) (.lf 61200351 87568834))) (.spC (.spT (.lf 52645363 75095677) (.lf 61260058 87419478)) (.spT (.lf 52748286 74951818) (.lf 61379824 87299712))))))) = true) ∧
    (evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 92366884 145359459) (.lf 108467534 170781538)) (.spT (.lf 92366884 144194281) (.lf 108467534 169616359))) (.spC (.spT (.lf 92456910 143217210) (.lf 108573252 168664066)) (.spT (.lf 92637666 142212270) (.lf 108785516 167708876)))) (.spC (.spC (.spT (.lf 92817366 141370438) (.lf 108996540 166916502)) (.spT (.lf 92998827 141321327) (.lf 109209632 166064134))) (.spC (.spT (.lf 93271019 140662177) (.lf 109529269 165477402)) (.spT (.lf 93499177 139904859) (.lf 109797198 164780787))))) (.spC (.spC (.spC (.spT (.lf 93770525 139238134) (.lf 110115845 164186255)) (.spT (.lf 93614378 138626173) (.lf 110439082 163647528))) (.spC (.spT (.lf 93934618 138540998) (.lf 110816877 163215068)) (.spT (.lf 94302268 138010701) (.lf 111250602 162781343)))) (.spC (.spC (.spT (.lf 94670862 137532013) (.lf 111685441 162399474)) (.spT (.lf 95041393 137161481) (.lf 112122566 162126271))) (.spC (.spT (.lf 95413378 137174334) (.lf 112561405 161797142)) (.spT (.lf 95786816 136802617) (.lf 113001958 161521796)))))) = true) ∧
    (evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 172408649 272104500) (.lf 204336176 323188544)) (.spT (.lf 173083438 269106999) (.lf 205135926 319589668))) (.spC (.spT (.lf 174102250 266792398) (.lf 206343408 317169206)) (.spT (.lf 175124377 265289966) (.lf 207554817 314746387)))) (.spC (.spC (.spT (.lf 176562530 263245285) (.lf 209259295 313107852)) (.spT (.lf 177621050 262218806) (.lf 211002268 311672462))) (.spC (.spT (.lf 179430257 261623604) (.lf 212658083 310634646)) (.spT (.lf 181192833 260306567) (.lf 214747062 309799054))))) = true) ∧
    (evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 330251689 523976462) (.lf 393229918 625356050)) (.spT (.lf 334914066 515862481) (.lf 397856153 616103582))) (.spC (.spT (.lf 340052342 510174227) (.lf 404899533 609817471)) (.spT (.lf 346411589 507548022) (.lf 412471473 605832240)))) = true) ∧
    (evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 638290614 1020362289) (.lf 756492580 1218350581)) (.spT (.lf 661086708 998516033) (.lf 783510172 1191332989))) = true) ∧
    (evalC4Tree fn4_B12_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1212897312 1952596240) (.lf 1212897312 1952596240)) (.lf 1619050999 2664756130)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B12_sub_62, c4_B12_sub_63, c4_B12_sub_64, c4_B12_sub_65, c4_B12_sub_66, c4_B12_sub_67, c4_B12_sub_68, c4_B12_bot_s1_2⟩
