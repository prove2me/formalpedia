-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:42:00.725861+00:00
-- url     : https://prove2.me/submissions/ddc2c6db-6318-4d02-a513-94c974929cd1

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

private theorem c4_B0c_sub_49_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33317716 33317716) (.lf 37365216 38683182)) (.spT (.lf 33266182 33266182) (.lf 37310535 38628501))) (.spC (.spT (.lf 33216189 33216189) (.lf 37274117 38573891)) (.spT (.lf 33167687 33167687) (.lf 42606110 42606110)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_49_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33120631 33120631) (.lf 42572912 42572912)) (.spT (.lf 33074976 33074976) (.lf 42541053 42541053))) (.spC (.spT (.lf 33030680 33030680) (.lf 42510492 42510492)) (.spT (.lf 32987701 32987701) (.lf 42481189 42481189)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_49_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32946000 32946000) (.lf 42453105 42453105)) (.spT (.lf 32905540 32905540) (.lf 42426204 42426204))) (.spC (.spT (.lf 32866283 32866283) (.lf 42400449 42400449)) (.spT (.lf 32828196 32828196) (.lf 42375806 42375806)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_49_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32791243 32791243) (.lf 42352243 42352243)) (.spT (.lf 32755394 32755394) (.lf 42329727 42329727))) (.spC (.spT (.lf 32720616 32720616) (.lf 42308229 42308229)) (.spT (.lf 32686879 32686879) (.lf 42287719 42287719)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_49_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32654155 32654155) (.lf 42268168 42268168)) (.spT (.lf 32622415 32622415) (.lf 42249550 42249550))) (.spC (.spT (.lf 32591632 32591632) (.lf 42231837 42231837)) (.spT (.lf 32561782 32561782) (.lf 42215006 42215006)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_49_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32532837 32532837) (.lf 42199030 42199030)) (.spT (.lf 32504774 32504774) (.lf 42183887 42183887))) (.spC (.spT (.lf 32477570 32477570) (.lf 42169555 42169555)) (.spT (.lf 32451203 32451203) (.lf 42156010 42156010)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_49_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32425649 32425649) (.lf 42143231 42143231)) (.spT (.lf 32400888 32400888) (.lf 42131199 42131199))) (.spC (.spT (.lf 32376901 32376901) (.lf 42119893 42119893)) (.spT (.lf 32353666 32353666) (.lf 42109295 42109295)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_49_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32331165 32331165) (.lf 42099385 42099385)) (.spT (.lf 32309380 32309380) (.lf 42090146 42090146))) (.spC (.spT (.lf 32288292 32288292) (.lf 42081560 42081560)) (.spT (.lf 32267884 32267884) (.lf 42073612 42073612)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_49 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 33317716 33317716) (.lf 37365216 38683182)) (.spT (.lf 33266182 33266182) (.lf 37310535 38628501))) (.spC (.spT (.lf 33216189 33216189) (.lf 37274117 38573891)) (.spT (.lf 33167687 33167687) (.lf 42606110 42606110)))) (.spC (.spC (.spT (.lf 33120631 33120631) (.lf 42572912 42572912)) (.spT (.lf 33074976 33074976) (.lf 42541053 42541053))) (.spC (.spT (.lf 33030680 33030680) (.lf 42510492 42510492)) (.spT (.lf 32987701 32987701) (.lf 42481189 42481189))))) (.spC (.spC (.spC (.spT (.lf 32946000 32946000) (.lf 42453105 42453105)) (.spT (.lf 32905540 32905540) (.lf 42426204 42426204))) (.spC (.spT (.lf 32866283 32866283) (.lf 42400449 42400449)) (.spT (.lf 32828196 32828196) (.lf 42375806 42375806)))) (.spC (.spC (.spT (.lf 32791243 32791243) (.lf 42352243 42352243)) (.spT (.lf 32755394 32755394) (.lf 42329727 42329727))) (.spC (.spT (.lf 32720616 32720616) (.lf 42308229 42308229)) (.spT (.lf 32686879 32686879) (.lf 42287719 42287719)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32654155 32654155) (.lf 42268168 42268168)) (.spT (.lf 32622415 32622415) (.lf 42249550 42249550))) (.spC (.spT (.lf 32591632 32591632) (.lf 42231837 42231837)) (.spT (.lf 32561782 32561782) (.lf 42215006 42215006)))) (.spC (.spC (.spT (.lf 32532837 32532837) (.lf 42199030 42199030)) (.spT (.lf 32504774 32504774) (.lf 42183887 42183887))) (.spC (.spT (.lf 32477570 32477570) (.lf 42169555 42169555)) (.spT (.lf 32451203 32451203) (.lf 42156010 42156010))))) (.spC (.spC (.spC (.spT (.lf 32425649 32425649) (.lf 42143231 42143231)) (.spT (.lf 32400888 32400888) (.lf 42131199 42131199))) (.spC (.spT (.lf 32376901 32376901) (.lf 42119893 42119893)) (.spT (.lf 32353666 32353666) (.lf 42109295 42109295)))) (.spC (.spC (.spT (.lf 32331165 32331165) (.lf 42099385 42099385)) (.spT (.lf 32309380 32309380) (.lf 42090146 42090146))) (.spC (.spT (.lf 32288292 32288292) (.lf 42081560 42081560)) (.spT (.lf 32267884 32267884) (.lf 42073612 42073612))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B0c_sub_49_p0 c4_B0c_sub_49_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B0c_sub_49_p2 c4_B0c_sub_49_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B0c_sub_49_p4 c4_B0c_sub_49_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B0c_sub_49_p6 c4_B0c_sub_49_p7)))

private theorem c4_B0c_sub_50_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58441367 58441367) (.lf 65868581 68838228)) (.spT (.lf 58241386 58241386) (.lf 65740056 68677573))) (.spC (.spT (.lf 58060068 58060068) (.lf 76021570 76021570)) (.spT (.lf 57895736 57895736) (.lf 75922103 75922103)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_50_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56548891 58943678) (.lf 75837357 75837357)) (.spT (.lf 56338674 58702327) (.lf 75766034 75766034))) (.spC (.spT (.lf 56283629 58615961) (.lf 75706976 75706976)) (.spT (.lf 56201262 58534340) (.lf 75659151 75659151)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_50_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 56174127 58476096) (.lf 56174127 58476096)) (.lf 75621630 75621630)) (.spT (.spC (.lf 56119296 58390004) (.lf 56119296 58390004)) (.lf 75593580 75593580))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_50_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 56091921 58362908) (.lf 56091921 58362908)) (.lf 75574250 75574250)) (.spT (.spC (.lf 55937703 58177227) (.lf 55937703 58177227)) (.lf 75562962 75562962))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_50_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 55910416 58150187) (.lf 55910416 58150187)) (.lf 75559101 75559101)) (.spT (.spC (.lf 55756411 57996429) (.lf 55756411 57996429)) (.lf 75562111 75562111))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_50_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 55756411 57964749) (.lf 55756411 57964749)) (.lf 75571485 75571485)) (.spT (.spC (.lf 55729186 57937772) (.lf 55729186 57937772)) (.lf 75586761 75586761))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_50 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 58441367 58441367) (.lf 65868581 68838228)) (.spT (.lf 58241386 58241386) (.lf 65740056 68677573))) (.spC (.spT (.lf 58060068 58060068) (.lf 76021570 76021570)) (.spT (.lf 57895736 57895736) (.lf 75922103 75922103)))) (.spC (.spC (.spT (.lf 56548891 58943678) (.lf 75837357 75837357)) (.spT (.lf 56338674 58702327) (.lf 75766034 75766034))) (.spC (.spT (.lf 56283629 58615961) (.lf 75706976 75706976)) (.spT (.lf 56201262 58534340) (.lf 75659151 75659151))))) (.spC (.spC (.spC (.spT (.spC (.lf 56174127 58476096) (.lf 56174127 58476096)) (.lf 75621630 75621630)) (.spT (.spC (.lf 56119296 58390004) (.lf 56119296 58390004)) (.lf 75593580 75593580))) (.spC (.spT (.spC (.lf 56091921 58362908) (.lf 56091921 58362908)) (.lf 75574250 75574250)) (.spT (.spC (.lf 55937703 58177227) (.lf 55937703 58177227)) (.lf 75562962 75562962)))) (.spC (.spC (.spT (.spC (.lf 55910416 58150187) (.lf 55910416 58150187)) (.lf 75559101 75559101)) (.spT (.spC (.lf 55756411 57996429) (.lf 55756411 57996429)) (.lf 75562111 75562111))) (.spC (.spT (.spC (.lf 55756411 57964749) (.lf 55756411 57964749)) (.lf 75571485 75571485)) (.spT (.spC (.lf 55729186 57937772) (.lf 55729186 57937772)) (.lf 75586761 75586761)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B0c_sub_50_p0 c4_B0c_sub_50_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B0c_sub_50_p2 c4_B0c_sub_50_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B0c_sub_50_p4 c4_B0c_sub_50_p5)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 33317716 33317716) (.lf 37365216 38683182)) (.spT (.lf 33266182 33266182) (.lf 37310535 38628501))) (.spC (.spT (.lf 33216189 33216189) (.lf 37274117 38573891)) (.spT (.lf 33167687 33167687) (.lf 42606110 42606110)))) (.spC (.spC (.spT (.lf 33120631 33120631) (.lf 42572912 42572912)) (.spT (.lf 33074976 33074976) (.lf 42541053 42541053))) (.spC (.spT (.lf 33030680 33030680) (.lf 42510492 42510492)) (.spT (.lf 32987701 32987701) (.lf 42481189 42481189))))) (.spC (.spC (.spC (.spT (.lf 32946000 32946000) (.lf 42453105 42453105)) (.spT (.lf 32905540 32905540) (.lf 42426204 42426204))) (.spC (.spT (.lf 32866283 32866283) (.lf 42400449 42400449)) (.spT (.lf 32828196 32828196) (.lf 42375806 42375806)))) (.spC (.spC (.spT (.lf 32791243 32791243) (.lf 42352243 42352243)) (.spT (.lf 32755394 32755394) (.lf 42329727 42329727))) (.spC (.spT (.lf 32720616 32720616) (.lf 42308229 42308229)) (.spT (.lf 32686879 32686879) (.lf 42287719 42287719)))))) (.spC (.spC (.spC (.spC (.spT (.lf 32654155 32654155) (.lf 42268168 42268168)) (.spT (.lf 32622415 32622415) (.lf 42249550 42249550))) (.spC (.spT (.lf 32591632 32591632) (.lf 42231837 42231837)) (.spT (.lf 32561782 32561782) (.lf 42215006 42215006)))) (.spC (.spC (.spT (.lf 32532837 32532837) (.lf 42199030 42199030)) (.spT (.lf 32504774 32504774) (.lf 42183887 42183887))) (.spC (.spT (.lf 32477570 32477570) (.lf 42169555 42169555)) (.spT (.lf 32451203 32451203) (.lf 42156010 42156010))))) (.spC (.spC (.spC (.spT (.lf 32425649 32425649) (.lf 42143231 42143231)) (.spT (.lf 32400888 32400888) (.lf 42131199 42131199))) (.spC (.spT (.lf 32376901 32376901) (.lf 42119893 42119893)) (.spT (.lf 32353666 32353666) (.lf 42109295 42109295)))) (.spC (.spC (.spT (.lf 32331165 32331165) (.lf 42099385 42099385)) (.spT (.lf 32309380 32309380) (.lf 42090146 42090146))) (.spC (.spT (.lf 32288292 32288292) (.lf 42081560 42081560)) (.spT (.lf 32267884 32267884) (.lf 42073612 42073612))))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 58441367 58441367) (.lf 65868581 68838228)) (.spT (.lf 58241386 58241386) (.lf 65740056 68677573))) (.spC (.spT (.lf 58060068 58060068) (.lf 76021570 76021570)) (.spT (.lf 57895736 57895736) (.lf 75922103 75922103)))) (.spC (.spC (.spT (.lf 56548891 58943678) (.lf 75837357 75837357)) (.spT (.lf 56338674 58702327) (.lf 75766034 75766034))) (.spC (.spT (.lf 56283629 58615961) (.lf 75706976 75706976)) (.spT (.lf 56201262 58534340) (.lf 75659151 75659151))))) (.spC (.spC (.spC (.spT (.spC (.lf 56174127 58476096) (.lf 56174127 58476096)) (.lf 75621630 75621630)) (.spT (.spC (.lf 56119296 58390004) (.lf 56119296 58390004)) (.lf 75593580 75593580))) (.spC (.spT (.spC (.lf 56091921 58362908) (.lf 56091921 58362908)) (.lf 75574250 75574250)) (.spT (.spC (.lf 55937703 58177227) (.lf 55937703 58177227)) (.lf 75562962 75562962)))) (.spC (.spC (.spT (.spC (.lf 55910416 58150187) (.lf 55910416 58150187)) (.lf 75559101 75559101)) (.spT (.spC (.lf 55756411 57996429) (.lf 55756411 57996429)) (.lf 75562111 75562111))) (.spC (.spT (.spC (.lf 55756411 57964749) (.lf 55756411 57964749)) (.lf 75571485 75571485)) (.spT (.spC (.lf 55729186 57937772) (.lf 55729186 57937772)) (.lf 75586761 75586761)))))) = true) :=
  ⟨c4_B0c_sub_49, c4_B0c_sub_50⟩
