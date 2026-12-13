-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:35:56.381204+00:00
-- url     : https://prove2.me/submissions/7bc0e2ec-09c9-432f-a921-21fcff9f0647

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_35_p0 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15663287 26653285) (.lf 19655889 33563559)) (.spT (.lf 15434215 26438119) (.lf 19560194 33314750))) (.spC (.spT (.lf 15495817 26097515) (.lf 19445731 33085825)) (.spT (.lf 15269122 25885183) (.lf 19350967 32839437)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_35_p1 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15180368 25700275) (.lf 19238486 32614106)) (.spT (.lf 15106462 25378307) (.lf 19144823 32408046))) (.spC (.spT (.lf 14883975 25188406) (.lf 19051487 32183874)) (.spT (.lf 14825947 24937293) (.lf 18977213 31979618)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_35_p2 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 14755014 24752791) (.lf 18886418 31761423)) (.spT (.lf 14624002 24522550) (.lf 18812787 31577345))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_35_p3 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 14552790 24355277) (.lf 14552790 24355277)) (.lf 18721177 31375718)) (.spT (.spC (.lf 14481801 24134104) (.lf 14481801 24134104)) (.lf 18629854 31193073))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_35_p4 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 14366671 23990640) (.lf 14338612 23920490)) (.lf 18575090 31028858)) (.spT (.spC (.lf 14296727 23771833) (.spT (.lf 12126999 20225356) (.lf 14240880 23729948))) (.lf 18484657 30847990))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_35_p5 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12091494 20090432) (.lf 14199185 23640228)) (.spT (.lf 12055931 20017348) (.lf 14157423 23556703))) (.lf 18430537 30667826)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_35_p6 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12016251 19936919) (.lf 14110826 23464626)) (.spT (.lf 11937859 19861424) (.lf 14083373 23382267))) (.lf 18358753 30506312)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_35 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 15663287 26653285) (.lf 19655889 33563559)) (.spT (.lf 15434215 26438119) (.lf 19560194 33314750))) (.spC (.spT (.lf 15495817 26097515) (.lf 19445731 33085825)) (.spT (.lf 15269122 25885183) (.lf 19350967 32839437)))) (.spC (.spC (.spT (.lf 15180368 25700275) (.lf 19238486 32614106)) (.spT (.lf 15106462 25378307) (.lf 19144823 32408046))) (.spC (.spT (.lf 14883975 25188406) (.lf 19051487 32183874)) (.spT (.lf 14825947 24937293) (.lf 18977213 31979618))))) (.spC (.spC (.spC (.spT (.lf 14755014 24752791) (.lf 18886418 31761423)) (.spT (.lf 14624002 24522550) (.lf 18812787 31577345))) (.spC (.spT (.spC (.lf 14552790 24355277) (.lf 14552790 24355277)) (.lf 18721177 31375718)) (.spT (.spC (.lf 14481801 24134104) (.lf 14481801 24134104)) (.lf 18629854 31193073)))) (.spC (.spC (.spT (.spC (.lf 14366671 23990640) (.lf 14338612 23920490)) (.lf 18575090 31028858)) (.spT (.spC (.lf 14296727 23771833) (.spT (.lf 12126999 20225356) (.lf 14240880 23729948))) (.lf 18484657 30847990))) (.spC (.spT (.spC (.spT (.lf 12091494 20090432) (.lf 14199185 23640228)) (.spT (.lf 12055931 20017348) (.lf 14157423 23556703))) (.lf 18430537 30667826)) (.spT (.spC (.spT (.lf 12016251 19936919) (.lf 14110826 23464626)) (.spT (.lf 11937859 19861424) (.lf 14083373 23382267))) (.lf 18358753 30506312)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B8_sub_35_p0 c4_B8_sub_35_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩) (by decide +kernel) c4_B8_sub_35_p2 c4_B8_sub_35_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) c4_B8_sub_35_p4 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩) (by decide +kernel) c4_B8_sub_35_p5 c4_B8_sub_35_p6))))

private theorem c4_B8_sub_36_p0 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11904938 19735919) (.lf 14044535 23301914)) (.spT (.lf 11870162 19657446) (.lf 14003509 23213024))) (.lf 18290297 30334089)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p1 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11835431 19583994) (.lf 13962536 23129169)) (.spT (.lf 11800791 19512638) (.lf 13921670 23047438))) (.lf 18218990 30191475)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p2 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11717832 19385890) (.lf 13887801 22966339)) (.spT (.lf 11683469 19314937) (.lf 13847074 22884886))) (.lf 18156900 30031727)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p3 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11652330 19244475) (.lf 13810169 22804909)) (.spT (.lf 11623937 19172389) (.lf 13776518 22724148))) (.lf 18094931 29890084)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p4 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11603651 19112543) (.lf 13752475 22658103)) (.spT (.lf 11558588 19039525) (.lf 13699067 22571316))) (.lf 18041881 29739850)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p5 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11536024 18968777) (.lf 13672324 22493673)) (.spT (.lf 11502325 18905853) (.lf 13632386 22420453))) (.lf 17989127 29607965)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p6 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11421144 18788843) (.lf 13599129 22347991)) (.spT (.lf 11393301 18724585) (.lf 13565977 22275055))) (.lf 17918994 29467698)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p7 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11365507 18607857) (.lf 13532883 22202529)) (.spT (.lf 11337745 18543915) (.lf 13499827 22129807))) (.lf 17866548 29327843)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p8 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11301602 18486211) (.lf 13456791 22060671)) (.spT (.lf 11227109 18421042) (.lf 13430560 21988534))) (.lf 17814628 29188928)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p9 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11199747 18309606) (.lf 13397828 21920739)) (.spT (.lf 11172417 18239953) (.lf 13365134 21842275))) (.lf 17762539 29067386)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p10 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11150606 18247043) (.lf 13339043 21790226)) (.spT (.lf 11076803 18136770) (.lf 13312965 21725030))) (.lf 17710534 28946013)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p11 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11098242 18078738) (.lf 13276402 21657144)) (.spT (.lf 11071187 17970996) (.lf 13244036 21592412))) (.lf 17675977 28825063)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p12 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11049570 17914475) (.lf 13218177 21528820)) (.spT (.lf 11022607 17858784) (.lf 13185922 21464310))) (.lf 17615635 28695924)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p13 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10949692 17802568) (.lf 13160193 21401058)) (.spT (.lf 10871626 17746986) (.lf 13128001 21336674))) (.lf 17581263 28592808)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p14 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10845174 17697747) (.lf 13096059 21278701)) (.spT (.lf 10823909 17640572) (.lf 13070381 21214505))) (.lf 17529889 28472974)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_36_p15 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10811002 17538447) (.lf 13054794 21159112)) (.spT (.lf 10779513 17485620) (.lf 13016771 21095740))) (.lf 17487154 28361863)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_36 :
    evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11904938 19735919) (.lf 14044535 23301914)) (.spT (.lf 11870162 19657446) (.lf 14003509 23213024))) (.lf 18290297 30334089)) (.spT (.spC (.spT (.lf 11835431 19583994) (.lf 13962536 23129169)) (.spT (.lf 11800791 19512638) (.lf 13921670 23047438))) (.lf 18218990 30191475))) (.spC (.spT (.spC (.spT (.lf 11717832 19385890) (.lf 13887801 22966339)) (.spT (.lf 11683469 19314937) (.lf 13847074 22884886))) (.lf 18156900 30031727)) (.spT (.spC (.spT (.lf 11652330 19244475) (.lf 13810169 22804909)) (.spT (.lf 11623937 19172389) (.lf 13776518 22724148))) (.lf 18094931 29890084)))) (.spC (.spC (.spT (.spC (.spT (.lf 11603651 19112543) (.lf 13752475 22658103)) (.spT (.lf 11558588 19039525) (.lf 13699067 22571316))) (.lf 18041881 29739850)) (.spT (.spC (.spT (.lf 11536024 18968777) (.lf 13672324 22493673)) (.spT (.lf 11502325 18905853) (.lf 13632386 22420453))) (.lf 17989127 29607965))) (.spC (.spT (.spC (.spT (.lf 11421144 18788843) (.lf 13599129 22347991)) (.spT (.lf 11393301 18724585) (.lf 13565977 22275055))) (.lf 17918994 29467698)) (.spT (.spC (.spT (.lf 11365507 18607857) (.lf 13532883 22202529)) (.spT (.lf 11337745 18543915) (.lf 13499827 22129807))) (.lf 17866548 29327843))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11301602 18486211) (.lf 13456791 22060671)) (.spT (.lf 11227109 18421042) (.lf 13430560 21988534))) (.lf 17814628 29188928)) (.spT (.spC (.spT (.lf 11199747 18309606) (.lf 13397828 21920739)) (.spT (.lf 11172417 18239953) (.lf 13365134 21842275))) (.lf 17762539 29067386))) (.spC (.spT (.spC (.spT (.lf 11150606 18247043) (.lf 13339043 21790226)) (.spT (.lf 11076803 18136770) (.lf 13312965 21725030))) (.lf 17710534 28946013)) (.spT (.spC (.spT (.lf 11098242 18078738) (.lf 13276402 21657144)) (.spT (.lf 11071187 17970996) (.lf 13244036 21592412))) (.lf 17675977 28825063)))) (.spC (.spC (.spT (.spC (.spT (.lf 11049570 17914475) (.lf 13218177 21528820)) (.spT (.lf 11022607 17858784) (.lf 13185922 21464310))) (.lf 17615635 28695924)) (.spT (.spC (.spT (.lf 10949692 17802568) (.lf 13160193 21401058)) (.spT (.lf 10871626 17746986) (.lf 13128001 21336674))) (.lf 17581263 28592808))) (.spC (.spT (.spC (.spT (.lf 10845174 17697747) (.lf 13096059 21278701)) (.spT (.lf 10823909 17640572) (.lf 13070381 21214505))) (.lf 17529889 28472974)) (.spT (.spC (.spT (.lf 10811002 17538447) (.lf 13054794 21159112)) (.spT (.lf 10779513 17485620) (.lf 13016771 21095740))) (.lf 17487154 28361863)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩) (by decide +kernel) c4_B8_sub_36_p0 c4_B8_sub_36_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩) (by decide +kernel) c4_B8_sub_36_p2 c4_B8_sub_36_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) c4_B8_sub_36_p4 c4_B8_sub_36_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) c4_B8_sub_36_p6 c4_B8_sub_36_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) c4_B8_sub_36_p8 c4_B8_sub_36_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) c4_B8_sub_36_p10 c4_B8_sub_36_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) c4_B8_sub_36_p12 c4_B8_sub_36_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) c4_B8_sub_36_p14 c4_B8_sub_36_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 15663287 26653285) (.lf 19655889 33563559)) (.spT (.lf 15434215 26438119) (.lf 19560194 33314750))) (.spC (.spT (.lf 15495817 26097515) (.lf 19445731 33085825)) (.spT (.lf 15269122 25885183) (.lf 19350967 32839437)))) (.spC (.spC (.spT (.lf 15180368 25700275) (.lf 19238486 32614106)) (.spT (.lf 15106462 25378307) (.lf 19144823 32408046))) (.spC (.spT (.lf 14883975 25188406) (.lf 19051487 32183874)) (.spT (.lf 14825947 24937293) (.lf 18977213 31979618))))) (.spC (.spC (.spC (.spT (.lf 14755014 24752791) (.lf 18886418 31761423)) (.spT (.lf 14624002 24522550) (.lf 18812787 31577345))) (.spC (.spT (.spC (.lf 14552790 24355277) (.lf 14552790 24355277)) (.lf 18721177 31375718)) (.spT (.spC (.lf 14481801 24134104) (.lf 14481801 24134104)) (.lf 18629854 31193073)))) (.spC (.spC (.spT (.spC (.lf 14366671 23990640) (.lf 14338612 23920490)) (.lf 18575090 31028858)) (.spT (.spC (.lf 14296727 23771833) (.spT (.lf 12126999 20225356) (.lf 14240880 23729948))) (.lf 18484657 30847990))) (.spC (.spT (.spC (.spT (.lf 12091494 20090432) (.lf 14199185 23640228)) (.spT (.lf 12055931 20017348) (.lf 14157423 23556703))) (.lf 18430537 30667826)) (.spT (.spC (.spT (.lf 12016251 19936919) (.lf 14110826 23464626)) (.spT (.lf 11937859 19861424) (.lf 14083373 23382267))) (.lf 18358753 30506312)))))) = true) ∧
    (evalC4Tree fn4_B8_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11904938 19735919) (.lf 14044535 23301914)) (.spT (.lf 11870162 19657446) (.lf 14003509 23213024))) (.lf 18290297 30334089)) (.spT (.spC (.spT (.lf 11835431 19583994) (.lf 13962536 23129169)) (.spT (.lf 11800791 19512638) (.lf 13921670 23047438))) (.lf 18218990 30191475))) (.spC (.spT (.spC (.spT (.lf 11717832 19385890) (.lf 13887801 22966339)) (.spT (.lf 11683469 19314937) (.lf 13847074 22884886))) (.lf 18156900 30031727)) (.spT (.spC (.spT (.lf 11652330 19244475) (.lf 13810169 22804909)) (.spT (.lf 11623937 19172389) (.lf 13776518 22724148))) (.lf 18094931 29890084)))) (.spC (.spC (.spT (.spC (.spT (.lf 11603651 19112543) (.lf 13752475 22658103)) (.spT (.lf 11558588 19039525) (.lf 13699067 22571316))) (.lf 18041881 29739850)) (.spT (.spC (.spT (.lf 11536024 18968777) (.lf 13672324 22493673)) (.spT (.lf 11502325 18905853) (.lf 13632386 22420453))) (.lf 17989127 29607965))) (.spC (.spT (.spC (.spT (.lf 11421144 18788843) (.lf 13599129 22347991)) (.spT (.lf 11393301 18724585) (.lf 13565977 22275055))) (.lf 17918994 29467698)) (.spT (.spC (.spT (.lf 11365507 18607857) (.lf 13532883 22202529)) (.spT (.lf 11337745 18543915) (.lf 13499827 22129807))) (.lf 17866548 29327843))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11301602 18486211) (.lf 13456791 22060671)) (.spT (.lf 11227109 18421042) (.lf 13430560 21988534))) (.lf 17814628 29188928)) (.spT (.spC (.spT (.lf 11199747 18309606) (.lf 13397828 21920739)) (.spT (.lf 11172417 18239953) (.lf 13365134 21842275))) (.lf 17762539 29067386))) (.spC (.spT (.spC (.spT (.lf 11150606 18247043) (.lf 13339043 21790226)) (.spT (.lf 11076803 18136770) (.lf 13312965 21725030))) (.lf 17710534 28946013)) (.spT (.spC (.spT (.lf 11098242 18078738) (.lf 13276402 21657144)) (.spT (.lf 11071187 17970996) (.lf 13244036 21592412))) (.lf 17675977 28825063)))) (.spC (.spC (.spT (.spC (.spT (.lf 11049570 17914475) (.lf 13218177 21528820)) (.spT (.lf 11022607 17858784) (.lf 13185922 21464310))) (.lf 17615635 28695924)) (.spT (.spC (.spT (.lf 10949692 17802568) (.lf 13160193 21401058)) (.spT (.lf 10871626 17746986) (.lf 13128001 21336674))) (.lf 17581263 28592808))) (.spC (.spT (.spC (.spT (.lf 10845174 17697747) (.lf 13096059 21278701)) (.spT (.lf 10823909 17640572) (.lf 13070381 21214505))) (.lf 17529889 28472974)) (.spT (.spC (.spT (.lf 10811002 17538447) (.lf 13054794 21159112)) (.spT (.lf 10779513 17485620) (.lf 13016771 21095740))) (.lf 17487154 28361863)))))) = true) :=
  ⟨c4_B8_sub_35, c4_B8_sub_36⟩
