-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P11_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:13:38.807501+00:00
-- url     : https://prove2.me/submissions/bd4f7cce-7990-47e2-b613-60dcdd6a7d77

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_181_p0 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42874733 42874733) (.lf 54408357 54408357)) (.spT (.lf 42760879 42760879) (.lf 54263876 54263876))) (.spC (.spT (.lf 42648912 42648912) (.lf 54121790 54121790)) (.spT (.lf 42538805 42538805) (.lf 53982063 53982063)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_181_p1 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42430530 42430530) (.lf 53844660 53844660)) (.spT (.lf 42324059 42324059) (.lf 53709548 53709548))) (.spC (.spT (.lf 42219367 42219367) (.lf 53576693 53576693)) (.spT (.lf 42116428 42116428) (.lf 53446063 53446063)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_181_p2 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42015218 42015218) (.lf 53317627 53317627)) (.spT (.lf 41915712 41915712) (.lf 53191353 53191353))) (.spC (.spT (.lf 41817886 41817886) (.lf 53067211 53067211)) (.spT (.lf 41721718 41721718) (.lf 52945173 52945173)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_181_p3 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41627185 41627185) (.lf 52825210 52825210)) (.spT (.lf 41534265 41534265) (.lf 52707294 52707294))) (.spC (.spT (.lf 41442937 41442937) (.lf 52591398 52591398)) (.spT (.lf 41353180 41353180) (.lf 52477496 52477496)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_181_p4 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41264974 41264974) (.lf 52365562 52365562)) (.spT (.lf 41178299 41178299) (.lf 52255570 52255570))) (.spC (.spT (.lf 41093135 41093135) (.lf 52147497 52147497)) (.spT (.lf 41009464 41009464) (.lf 52041318 52041318)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_181_p5 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40927267 40927267) (.lf 51937009 51937009)) (.spT (.lf 40846527 40846527) (.lf 51834549 51834549))) (.spC (.spT (.lf 40767226 40767226) (.lf 51733915 51733915)) (.spT (.lf 40689346 40689346) (.lf 51635085 51635085)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_181_p6 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40612872 40612872) (.lf 51538039 51538039)) (.spT (.lf 40537786 40537786) (.lf 51442755 51442755))) (.spC (.spT (.lf 40464074 40464074) (.lf 51349213 51349213)) (.spT (.lf 40391719 40391719) (.lf 51257395 51257395)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_181_p7 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40320707 40320707) (.lf 51167280 51167280)) (.spT (.lf 40251023 40251023) (.lf 51078850 51078850))) (.spC (.spT (.lf 40182653 40182653) (.lf 50992088 50992088)) (.spT (.lf 40115582 40115582) (.lf 50906974 50906974)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_181 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42874733 42874733) (.lf 54408357 54408357)) (.spT (.lf 42760879 42760879) (.lf 54263876 54263876))) (.spC (.spT (.lf 42648912 42648912) (.lf 54121790 54121790)) (.spT (.lf 42538805 42538805) (.lf 53982063 53982063)))) (.spC (.spC (.spT (.lf 42430530 42430530) (.lf 53844660 53844660)) (.spT (.lf 42324059 42324059) (.lf 53709548 53709548))) (.spC (.spT (.lf 42219367 42219367) (.lf 53576693 53576693)) (.spT (.lf 42116428 42116428) (.lf 53446063 53446063))))) (.spC (.spC (.spC (.spT (.lf 42015218 42015218) (.lf 53317627 53317627)) (.spT (.lf 41915712 41915712) (.lf 53191353 53191353))) (.spC (.spT (.lf 41817886 41817886) (.lf 53067211 53067211)) (.spT (.lf 41721718 41721718) (.lf 52945173 52945173)))) (.spC (.spC (.spT (.lf 41627185 41627185) (.lf 52825210 52825210)) (.spT (.lf 41534265 41534265) (.lf 52707294 52707294))) (.spC (.spT (.lf 41442937 41442937) (.lf 52591398 52591398)) (.spT (.lf 41353180 41353180) (.lf 52477496 52477496)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41264974 41264974) (.lf 52365562 52365562)) (.spT (.lf 41178299 41178299) (.lf 52255570 52255570))) (.spC (.spT (.lf 41093135 41093135) (.lf 52147497 52147497)) (.spT (.lf 41009464 41009464) (.lf 52041318 52041318)))) (.spC (.spC (.spT (.lf 40927267 40927267) (.lf 51937009 51937009)) (.spT (.lf 40846527 40846527) (.lf 51834549 51834549))) (.spC (.spT (.lf 40767226 40767226) (.lf 51733915 51733915)) (.spT (.lf 40689346 40689346) (.lf 51635085 51635085))))) (.spC (.spC (.spC (.spT (.lf 40612872 40612872) (.lf 51538039 51538039)) (.spT (.lf 40537786 40537786) (.lf 51442755 51442755))) (.spC (.spT (.lf 40464074 40464074) (.lf 51349213 51349213)) (.spT (.lf 40391719 40391719) (.lf 51257395 51257395)))) (.spC (.spC (.spT (.lf 40320707 40320707) (.lf 51167280 51167280)) (.spT (.lf 40251023 40251023) (.lf 51078850 51078850))) (.spC (.spT (.lf 40182653 40182653) (.lf 50992088 50992088)) (.spT (.lf 40115582 40115582) (.lf 50906974 50906974))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B0c_sub_181_p0 c4_B0c_sub_181_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B0c_sub_181_p2 c4_B0c_sub_181_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B0c_sub_181_p4 c4_B0c_sub_181_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B0c_sub_181_p6 c4_B0c_sub_181_p7)))

private theorem c4_B0c_sub_182_p0 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 65941982 65941982) (.lf 71117024 72180128)) (.spT (.lf 65766873 65766873) (.lf 70943737 71972183))) (.lf 94649680 94649680)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p1 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 65594667 65594667) (.lf 70736349 71795057)) (.spT (.lf 65425321 65425321) (.lf 70598461 71588225))) (.lf 94154653 94154653)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p2 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 65258791 65258791) (.lf 70391493 71416767)) (.spT (.lf 65095038 65095038) (.lf 70219974 71210944))) (.lf 93675945 93675945)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p3 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64934020 64934020) (.lf 70048605 71029534)) (.spT (.lf 64775699 64775699) (.lf 69877838 70858767))) (.lf 93213080 93213080)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p4 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64620035 64620035) (.lf 69708121 70684183)) (.spT (.lf 64466994 64466994) (.lf 69572105 70480160))) (.lf 92765609 92765609)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p5 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64316536 64316536) (.lf 69436089 70339681)) (.spT (.lf 64168628 64168628) (.lf 69266898 70170490))) (.lf 92333103 92333103)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p6 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64023235 64023235) (.lf 69132135 70002567)) (.spT (.lf 63880323 63880323) (.lf 68963685 69834117))) (.lf 91915154 91915154)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p7 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63739860 63739860) (.lf 68829039 69689271)) (.spT (.lf 63601812 63601812) (.lf 68694738 69521396))) (.lf 91511376 91511376)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p8 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63466150 63466150) (.lf 68529787 69358781)) (.spT (.lf 63332842 63332842) (.lf 68396135 69225130))) (.lf 91121399 91121399)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p9 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63201859 63201859) (.lf 68262614 69081476)) (.spT (.lf 63073171 63073171) (.lf 68129484 68915063))) (.lf 90744874 90744874)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p10 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62946751 62946751) (.lf 67996660 68783010)) (.spT (.lf 62822572 62822572) (.lf 67864048 68650399))) (.lf 90381467 90381467)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p11 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62700605 62700605) (.lf 67731550 68513031)) (.spT (.lf 62580825 62580825) (.lf 67632430 68380872))) (.lf 90030861 90030861)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p12 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62463206 62463206) (.lf 67467892 68217117)) (.spT (.lf 62347723 62347723) (.lf 67369159 68085472))) (.lf 89692753 89692753)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p13 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62234353 62234353) (.lf 67270425 67982018)) (.spT (.lf 62123070 62123070) (.lf 67139230 67850822))) (.lf 89366857 89366857)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p14 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62013853 62013853) (.lf 67041167 67715162)) (.spT (.lf 61906678 61906678) (.lf 66910419 67584414))) (.lf 89052900 89052900)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_182_p15 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61801523 61801523) (.lf 66812454 67448998)) (.spT (.lf 61698367 61698367) (.lf 66714679 67351224))) (.lf 88750622 88750622)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_182 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 65941982 65941982) (.lf 71117024 72180128)) (.spT (.lf 65766873 65766873) (.lf 70943737 71972183))) (.lf 94649680 94649680)) (.spT (.spC (.spT (.lf 65594667 65594667) (.lf 70736349 71795057)) (.spT (.lf 65425321 65425321) (.lf 70598461 71588225))) (.lf 94154653 94154653))) (.spC (.spT (.spC (.spT (.lf 65258791 65258791) (.lf 70391493 71416767)) (.spT (.lf 65095038 65095038) (.lf 70219974 71210944))) (.lf 93675945 93675945)) (.spT (.spC (.spT (.lf 64934020 64934020) (.lf 70048605 71029534)) (.spT (.lf 64775699 64775699) (.lf 69877838 70858767))) (.lf 93213080 93213080)))) (.spC (.spC (.spT (.spC (.spT (.lf 64620035 64620035) (.lf 69708121 70684183)) (.spT (.lf 64466994 64466994) (.lf 69572105 70480160))) (.lf 92765609 92765609)) (.spT (.spC (.spT (.lf 64316536 64316536) (.lf 69436089 70339681)) (.spT (.lf 64168628 64168628) (.lf 69266898 70170490))) (.lf 92333103 92333103))) (.spC (.spT (.spC (.spT (.lf 64023235 64023235) (.lf 69132135 70002567)) (.spT (.lf 63880323 63880323) (.lf 68963685 69834117))) (.lf 91915154 91915154)) (.spT (.spC (.spT (.lf 63739860 63739860) (.lf 68829039 69689271)) (.spT (.lf 63601812 63601812) (.lf 68694738 69521396))) (.lf 91511376 91511376))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 63466150 63466150) (.lf 68529787 69358781)) (.spT (.lf 63332842 63332842) (.lf 68396135 69225130))) (.lf 91121399 91121399)) (.spT (.spC (.spT (.lf 63201859 63201859) (.lf 68262614 69081476)) (.spT (.lf 63073171 63073171) (.lf 68129484 68915063))) (.lf 90744874 90744874))) (.spC (.spT (.spC (.spT (.lf 62946751 62946751) (.lf 67996660 68783010)) (.spT (.lf 62822572 62822572) (.lf 67864048 68650399))) (.lf 90381467 90381467)) (.spT (.spC (.spT (.lf 62700605 62700605) (.lf 67731550 68513031)) (.spT (.lf 62580825 62580825) (.lf 67632430 68380872))) (.lf 90030861 90030861)))) (.spC (.spC (.spT (.spC (.spT (.lf 62463206 62463206) (.lf 67467892 68217117)) (.spT (.lf 62347723 62347723) (.lf 67369159 68085472))) (.lf 89692753 89692753)) (.spT (.spC (.spT (.lf 62234353 62234353) (.lf 67270425 67982018)) (.spT (.lf 62123070 62123070) (.lf 67139230 67850822))) (.lf 89366857 89366857))) (.spC (.spT (.spC (.spT (.lf 62013853 62013853) (.lf 67041167 67715162)) (.spT (.lf 61906678 61906678) (.lf 66910419 67584414))) (.lf 89052900 89052900)) (.spT (.spC (.spT (.lf 61801523 61801523) (.lf 66812454 67448998)) (.spT (.lf 61698367 61698367) (.lf 66714679 67351224))) (.lf 88750622 88750622)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) c4_B0c_sub_182_p0 c4_B0c_sub_182_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) c4_B0c_sub_182_p2 c4_B0c_sub_182_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) c4_B0c_sub_182_p4 c4_B0c_sub_182_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) c4_B0c_sub_182_p6 c4_B0c_sub_182_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) c4_B0c_sub_182_p8 c4_B0c_sub_182_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) c4_B0c_sub_182_p10 c4_B0c_sub_182_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) c4_B0c_sub_182_p12 c4_B0c_sub_182_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) c4_B0c_sub_182_p14 c4_B0c_sub_182_p15))))

private theorem c4_B0c_sub_183_p0 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 117686174 117686174) (.lf 127901435 130182887)) (.spT (.lf 117070665 117070665) (.lf 127215804 129497256))) (.lf 174815217 174815217)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_183_p1 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 116475445 116475445) (.lf 126735464 128777102)) (.spT (.lf 115899925 115899925) (.lf 126058721 128161881))) (.lf 173042001 173042001)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_183_p2 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 115343545 115343545) (.lf 125427045 127430087)) (.spT (.lf 114805773 114805773) (.lf 124937573 126879431))) (.lf 171384500 171384500)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_183_p3 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114286101 114286101) (.lf 124330486 126317112)) (.spT (.lf 113784048 113784048) (.lf 123845767 125711213))) (.lf 169836361 169836361)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_183_p4 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113299156 113299156) (.lf 123371468 125157213)) (.spT (.lf 112830990 112830990) (.lf 122890488 124616110))) (.lf 168391839 168391839)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_183_p5 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112379134 112379134) (.lf 122428028 124108213)) (.spT (.lf 111943195 111943195) (.lf 121951654 123572293))) (.lf 167045738 167045738)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_183_p6 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111522796 111522796) (.lf 121500390 123060874)) (.spT (.lf 111117582 111117582) (.lf 121084699 122585799))) (.lf 165793353 165793353)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_183_p7 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110727212 110727212) (.lf 120647863 122144633)) (.spT (.lf 110351363 110351363) (.lf 120295435 121674729))) (.lf 164630428 164630428)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_183 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 117686174 117686174) (.lf 127901435 130182887)) (.spT (.lf 117070665 117070665) (.lf 127215804 129497256))) (.lf 174815217 174815217)) (.spT (.spC (.spT (.lf 116475445 116475445) (.lf 126735464 128777102)) (.spT (.lf 115899925 115899925) (.lf 126058721 128161881))) (.lf 173042001 173042001))) (.spC (.spT (.spC (.spT (.lf 115343545 115343545) (.lf 125427045 127430087)) (.spT (.lf 114805773 114805773) (.lf 124937573 126879431))) (.lf 171384500 171384500)) (.spT (.spC (.spT (.lf 114286101 114286101) (.lf 124330486 126317112)) (.spT (.lf 113784048 113784048) (.lf 123845767 125711213))) (.lf 169836361 169836361)))) (.spC (.spC (.spT (.spC (.spT (.lf 113299156 113299156) (.lf 123371468 125157213)) (.spT (.lf 112830990 112830990) (.lf 122890488 124616110))) (.lf 168391839 168391839)) (.spT (.spC (.spT (.lf 112379134 112379134) (.lf 122428028 124108213)) (.spT (.lf 111943195 111943195) (.lf 121951654 123572293))) (.lf 167045738 167045738))) (.spC (.spT (.spC (.spT (.lf 111522796 111522796) (.lf 121500390 123060874)) (.spT (.lf 111117582 111117582) (.lf 121084699 122585799))) (.lf 165793353 165793353)) (.spT (.spC (.spT (.lf 110727212 110727212) (.lf 120647863 122144633)) (.spT (.lf 110351363 110351363) (.lf 120295435 121674729))) (.lf 164630428 164630428))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B0c_sub_183_p0 c4_B0c_sub_183_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B0c_sub_183_p2 c4_B0c_sub_183_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B0c_sub_183_p4 c4_B0c_sub_183_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B0c_sub_183_p6 c4_B0c_sub_183_p7)))

private theorem c4_B0c_sub_184_p0 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 220766715 220766715) (.lf 240473268 245909325)) (.spT (.lf 218527396 218527396) (.lf 237905107 243341164))) (.spC (.lf 328377940 337696844) (.lf 328377940 337696844))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_184_p1 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 216434208 216434208) (.lf 235919112 241068520)) (.spT (.lf 214479129 214479129) (.lf 233853672 238544093))) (.spC (.lf 322582581 330766401) (.lf 322582581 330766401))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_184_p2 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 212654903 212654903) (.lf 232044888 236487282)) (.spT (.lf 210954969 210954969) (.lf 230463277 234679727))) (.lf 317058556 323869182)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_184_p3 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 209373386 209373386) (.lf 228669048 232531126)) (.spT (.lf 207904777 207904777) (.lf 226996676 230747262))) (.lf 312902934 318767730)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_184 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 220766715 220766715) (.lf 240473268 245909325)) (.spT (.lf 218527396 218527396) (.lf 237905107 243341164))) (.spC (.lf 328377940 337696844) (.lf 328377940 337696844))) (.spT (.spC (.spT (.lf 216434208 216434208) (.lf 235919112 241068520)) (.spT (.lf 214479129 214479129) (.lf 233853672 238544093))) (.spC (.lf 322582581 330766401) (.lf 322582581 330766401)))) (.spC (.spT (.spC (.spT (.lf 212654903 212654903) (.lf 232044888 236487282)) (.spT (.lf 210954969 210954969) (.lf 230463277 234679727))) (.lf 317058556 323869182)) (.spT (.spC (.spT (.lf 209373386 209373386) (.lf 228669048 232531126)) (.spT (.lf 207904777 207904777) (.lf 226996676 230747262))) (.lf 312902934 318767730)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B0c_sub_184_p0 c4_B0c_sub_184_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B0c_sub_184_p2 c4_B0c_sub_184_p3))

private theorem c4_B0c_sub_185_p0 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 416801242 430555783) (.lf 504122452 522828196)) (.spT (.lf 409157204 421610077) (.lf 452458938 466679229))) (.spC (.lf 627207765 652467678) (.spT (.lf 580337776 603164406) (.lf 622920212 648180125)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_185_p1 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 403605360 413554500) (.lf 445357638 457916296)) (.spT (.lf 397240104 406346534) (.lf 439280634 450103004))) (.spC (.lf 609115234 629037034) (.lf 606735877 625468000))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_185 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 416801242 430555783) (.lf 504122452 522828196)) (.spT (.lf 409157204 421610077) (.lf 452458938 466679229))) (.spC (.lf 627207765 652467678) (.spT (.lf 580337776 603164406) (.lf 622920212 648180125)))) (.spT (.spC (.spT (.lf 403605360 413554500) (.lf 445357638 457916296)) (.spT (.lf 397240104 406346534) (.lf 439280634 450103004))) (.spC (.lf 609115234 629037034) (.lf 606735877 625468000)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B0c_sub_185_p0 c4_B0c_sub_185_p1)

theorem c4_B0c_sub_186 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 797186249 838429514) (.lf 962121335 1020545338)) (.spT (.lf 774051724 805310337) (.lf 934546250 979179407))) (.spC (.spT (.lf 1121073510 1198375033) (.lf 1200815141 1289843374)) (.spT (.lf 1093056181 1152093013) (.lf 1168360677 1236525327)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_187_p0 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.lf 1498725406 1638952573) (.lf 1466899191 1572406850)) (.spC (.lf 1780537021 1975217432) (.lf 1759913040 1930532140))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_187_p1 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 2043982333 2299053883) (.lf 2103864628 2378896943)) (.lf 2020306862 2247757029)) (.spC (.spT (.lf 2284385847 2610364412) (.lf 2341008951 2683764732)) (.spT (.lf 2246637111 2492923900) (.lf 2305357367 2564227068)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_187 :
    evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1498725406 1638952573) (.lf 1466899191 1572406850)) (.spC (.lf 1780537021 1975217432) (.lf 1759913040 1930532140))) (.spT (.spC (.spT (.lf 2043982333 2299053883) (.lf 2103864628 2378896943)) (.lf 2020306862 2247757029)) (.spC (.spT (.lf 2284385847 2610364412) (.lf 2341008951 2683764732)) (.spT (.lf 2246637111 2492923900) (.lf 2305357367 2564227068))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0c_sub_187_p0 c4_B0c_sub_187_p1)

theorem c4_B0c_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42874733 42874733) (.lf 54408357 54408357)) (.spT (.lf 42760879 42760879) (.lf 54263876 54263876))) (.spC (.spT (.lf 42648912 42648912) (.lf 54121790 54121790)) (.spT (.lf 42538805 42538805) (.lf 53982063 53982063)))) (.spC (.spC (.spT (.lf 42430530 42430530) (.lf 53844660 53844660)) (.spT (.lf 42324059 42324059) (.lf 53709548 53709548))) (.spC (.spT (.lf 42219367 42219367) (.lf 53576693 53576693)) (.spT (.lf 42116428 42116428) (.lf 53446063 53446063))))) (.spC (.spC (.spC (.spT (.lf 42015218 42015218) (.lf 53317627 53317627)) (.spT (.lf 41915712 41915712) (.lf 53191353 53191353))) (.spC (.spT (.lf 41817886 41817886) (.lf 53067211 53067211)) (.spT (.lf 41721718 41721718) (.lf 52945173 52945173)))) (.spC (.spC (.spT (.lf 41627185 41627185) (.lf 52825210 52825210)) (.spT (.lf 41534265 41534265) (.lf 52707294 52707294))) (.spC (.spT (.lf 41442937 41442937) (.lf 52591398 52591398)) (.spT (.lf 41353180 41353180) (.lf 52477496 52477496)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41264974 41264974) (.lf 52365562 52365562)) (.spT (.lf 41178299 41178299) (.lf 52255570 52255570))) (.spC (.spT (.lf 41093135 41093135) (.lf 52147497 52147497)) (.spT (.lf 41009464 41009464) (.lf 52041318 52041318)))) (.spC (.spC (.spT (.lf 40927267 40927267) (.lf 51937009 51937009)) (.spT (.lf 40846527 40846527) (.lf 51834549 51834549))) (.spC (.spT (.lf 40767226 40767226) (.lf 51733915 51733915)) (.spT (.lf 40689346 40689346) (.lf 51635085 51635085))))) (.spC (.spC (.spC (.spT (.lf 40612872 40612872) (.lf 51538039 51538039)) (.spT (.lf 40537786 40537786) (.lf 51442755 51442755))) (.spC (.spT (.lf 40464074 40464074) (.lf 51349213 51349213)) (.spT (.lf 40391719 40391719) (.lf 51257395 51257395)))) (.spC (.spC (.spT (.lf 40320707 40320707) (.lf 51167280 51167280)) (.spT (.lf 40251023 40251023) (.lf 51078850 51078850))) (.spC (.spT (.lf 40182653 40182653) (.lf 50992088 50992088)) (.spT (.lf 40115582 40115582) (.lf 50906974 50906974))))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 65941982 65941982) (.lf 71117024 72180128)) (.spT (.lf 65766873 65766873) (.lf 70943737 71972183))) (.lf 94649680 94649680)) (.spT (.spC (.spT (.lf 65594667 65594667) (.lf 70736349 71795057)) (.spT (.lf 65425321 65425321) (.lf 70598461 71588225))) (.lf 94154653 94154653))) (.spC (.spT (.spC (.spT (.lf 65258791 65258791) (.lf 70391493 71416767)) (.spT (.lf 65095038 65095038) (.lf 70219974 71210944))) (.lf 93675945 93675945)) (.spT (.spC (.spT (.lf 64934020 64934020) (.lf 70048605 71029534)) (.spT (.lf 64775699 64775699) (.lf 69877838 70858767))) (.lf 93213080 93213080)))) (.spC (.spC (.spT (.spC (.spT (.lf 64620035 64620035) (.lf 69708121 70684183)) (.spT (.lf 64466994 64466994) (.lf 69572105 70480160))) (.lf 92765609 92765609)) (.spT (.spC (.spT (.lf 64316536 64316536) (.lf 69436089 70339681)) (.spT (.lf 64168628 64168628) (.lf 69266898 70170490))) (.lf 92333103 92333103))) (.spC (.spT (.spC (.spT (.lf 64023235 64023235) (.lf 69132135 70002567)) (.spT (.lf 63880323 63880323) (.lf 68963685 69834117))) (.lf 91915154 91915154)) (.spT (.spC (.spT (.lf 63739860 63739860) (.lf 68829039 69689271)) (.spT (.lf 63601812 63601812) (.lf 68694738 69521396))) (.lf 91511376 91511376))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 63466150 63466150) (.lf 68529787 69358781)) (.spT (.lf 63332842 63332842) (.lf 68396135 69225130))) (.lf 91121399 91121399)) (.spT (.spC (.spT (.lf 63201859 63201859) (.lf 68262614 69081476)) (.spT (.lf 63073171 63073171) (.lf 68129484 68915063))) (.lf 90744874 90744874))) (.spC (.spT (.spC (.spT (.lf 62946751 62946751) (.lf 67996660 68783010)) (.spT (.lf 62822572 62822572) (.lf 67864048 68650399))) (.lf 90381467 90381467)) (.spT (.spC (.spT (.lf 62700605 62700605) (.lf 67731550 68513031)) (.spT (.lf 62580825 62580825) (.lf 67632430 68380872))) (.lf 90030861 90030861)))) (.spC (.spC (.spT (.spC (.spT (.lf 62463206 62463206) (.lf 67467892 68217117)) (.spT (.lf 62347723 62347723) (.lf 67369159 68085472))) (.lf 89692753 89692753)) (.spT (.spC (.spT (.lf 62234353 62234353) (.lf 67270425 67982018)) (.spT (.lf 62123070 62123070) (.lf 67139230 67850822))) (.lf 89366857 89366857))) (.spC (.spT (.spC (.spT (.lf 62013853 62013853) (.lf 67041167 67715162)) (.spT (.lf 61906678 61906678) (.lf 66910419 67584414))) (.lf 89052900 89052900)) (.spT (.spC (.spT (.lf 61801523 61801523) (.lf 66812454 67448998)) (.spT (.lf 61698367 61698367) (.lf 66714679 67351224))) (.lf 88750622 88750622)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 117686174 117686174) (.lf 127901435 130182887)) (.spT (.lf 117070665 117070665) (.lf 127215804 129497256))) (.lf 174815217 174815217)) (.spT (.spC (.spT (.lf 116475445 116475445) (.lf 126735464 128777102)) (.spT (.lf 115899925 115899925) (.lf 126058721 128161881))) (.lf 173042001 173042001))) (.spC (.spT (.spC (.spT (.lf 115343545 115343545) (.lf 125427045 127430087)) (.spT (.lf 114805773 114805773) (.lf 124937573 126879431))) (.lf 171384500 171384500)) (.spT (.spC (.spT (.lf 114286101 114286101) (.lf 124330486 126317112)) (.spT (.lf 113784048 113784048) (.lf 123845767 125711213))) (.lf 169836361 169836361)))) (.spC (.spC (.spT (.spC (.spT (.lf 113299156 113299156) (.lf 123371468 125157213)) (.spT (.lf 112830990 112830990) (.lf 122890488 124616110))) (.lf 168391839 168391839)) (.spT (.spC (.spT (.lf 112379134 112379134) (.lf 122428028 124108213)) (.spT (.lf 111943195 111943195) (.lf 121951654 123572293))) (.lf 167045738 167045738))) (.spC (.spT (.spC (.spT (.lf 111522796 111522796) (.lf 121500390 123060874)) (.spT (.lf 111117582 111117582) (.lf 121084699 122585799))) (.lf 165793353 165793353)) (.spT (.spC (.spT (.lf 110727212 110727212) (.lf 120647863 122144633)) (.spT (.lf 110351363 110351363) (.lf 120295435 121674729))) (.lf 164630428 164630428))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 220766715 220766715) (.lf 240473268 245909325)) (.spT (.lf 218527396 218527396) (.lf 237905107 243341164))) (.spC (.lf 328377940 337696844) (.lf 328377940 337696844))) (.spT (.spC (.spT (.lf 216434208 216434208) (.lf 235919112 241068520)) (.spT (.lf 214479129 214479129) (.lf 233853672 238544093))) (.spC (.lf 322582581 330766401) (.lf 322582581 330766401)))) (.spC (.spT (.spC (.spT (.lf 212654903 212654903) (.lf 232044888 236487282)) (.spT (.lf 210954969 210954969) (.lf 230463277 234679727))) (.lf 317058556 323869182)) (.spT (.spC (.spT (.lf 209373386 209373386) (.lf 228669048 232531126)) (.spT (.lf 207904777 207904777) (.lf 226996676 230747262))) (.lf 312902934 318767730)))) = true) ∧
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 416801242 430555783) (.lf 504122452 522828196)) (.spT (.lf 409157204 421610077) (.lf 452458938 466679229))) (.spC (.lf 627207765 652467678) (.spT (.lf 580337776 603164406) (.lf 622920212 648180125)))) (.spT (.spC (.spT (.lf 403605360 413554500) (.lf 445357638 457916296)) (.spT (.lf 397240104 406346534) (.lf 439280634 450103004))) (.spC (.lf 609115234 629037034) (.lf 606735877 625468000)))) = true) ∧
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 797186249 838429514) (.lf 962121335 1020545338)) (.spT (.lf 774051724 805310337) (.lf 934546250 979179407))) (.spC (.spT (.lf 1121073510 1198375033) (.lf 1200815141 1289843374)) (.spT (.lf 1093056181 1152093013) (.lf 1168360677 1236525327)))) = true) ∧
    (evalC4Tree fn4_B0c_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1498725406 1638952573) (.lf 1466899191 1572406850)) (.spC (.lf 1780537021 1975217432) (.lf 1759913040 1930532140))) (.spT (.spC (.spT (.lf 2043982333 2299053883) (.lf 2103864628 2378896943)) (.lf 2020306862 2247757029)) (.spC (.spT (.lf 2284385847 2610364412) (.lf 2341008951 2683764732)) (.spT (.lf 2246637111 2492923900) (.lf 2305357367 2564227068))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B0c_sub_181, c4_B0c_sub_182, c4_B0c_sub_183, c4_B0c_sub_184, c4_B0c_sub_185, c4_B0c_sub_186, c4_B0c_sub_187, c4_B0c_bot_s2_1⟩
