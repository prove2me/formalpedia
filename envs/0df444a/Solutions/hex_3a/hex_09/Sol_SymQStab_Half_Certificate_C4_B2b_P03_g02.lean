-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:47.315748+00:00
-- url     : https://prove2.me/submissions/02b28a0b-e43c-4220-ad16-734e0a64c501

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_67_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11229205 11229205) (.lf 11569049 13280199)) (.spT (.lf 11212292 11212292) (.lf 11569049 13257559))) (.lf 17821280 17821280)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_67_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11195454 11195454) (.lf 11546475 13232176)) (.spT (.lf 11178694 11178694) (.lf 11535177 13215229))) (.lf 17784707 17784707)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_67_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23101712 23101712) (.lf 23722097 27249111)) (.spT (.lf 23062822 23062822) (.lf 23698954 27202824))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_67_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11162009 11162009) (.lf 11523934 13197355)) (.spT (.lf 11145399 11145399) (.lf 11501382 13186079))) (.lf 17748506 17748506)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_67_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11128864 11128864) (.lf 11482104 13154079)) (.spT (.lf 11112403 11112403) (.lf 11470956 13142931))) (.lf 17712670 17712670)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_67_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23024355 23024355) (.lf 23652667 27140762)) (.spT (.lf 22986306 22986306) (.lf 23629591 27106149))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_67_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11096016 11096016) (.lf 11454153 13124404)) (.spT (.lf 11079702 11079702) (.lf 11454153 13102163))) (.lf 17677194 17677194)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_67_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11063461 11063461) (.lf 11431749 13095892)) (.spT (.lf 11047293 11047293) (.lf 11409551 13062595))) (.lf 17642075 17642075)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_67_p8 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22948670 22948670) (.lf 23595055 27062714)) (.spT (.lf 22911440 22911440) (.lf 23560543 27016698))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_67_p9 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11031196 11031196) (.lf 11403918 13060237)) (.spT (.lf 11015171 11015171) (.lf 11392846 13027022))) (.lf 17607307 17607307)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_67_p10 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10999217 10999217) (.lf 11381601 13009735)) (.spT (.lf 10983333 10983333) (.lf 11359501 12993160))) (.lf 17572886 17572886)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_67_p11 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22874613 22874613) (.lf 23537445 26983994)) (.spT (.lf 22838182 22838182) (.lf 23503067 26926698))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_67 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11229205 11229205) (.lf 11569049 13280199)) (.spT (.lf 11212292 11212292) (.lf 11569049 13257559))) (.lf 17821280 17821280)) (.spT (.spC (.spT (.lf 11195454 11195454) (.lf 11546475 13232176)) (.spT (.lf 11178694 11178694) (.lf 11535177 13215229))) (.lf 17784707 17784707))) (.spC (.spT (.lf 23101712 23101712) (.lf 23722097 27249111)) (.spT (.lf 23062822 23062822) (.lf 23698954 27202824)))) (.spT (.spC (.spT (.spC (.spT (.lf 11162009 11162009) (.lf 11523934 13197355)) (.spT (.lf 11145399 11145399) (.lf 11501382 13186079))) (.lf 17748506 17748506)) (.spT (.spC (.spT (.lf 11128864 11128864) (.lf 11482104 13154079)) (.spT (.lf 11112403 11112403) (.lf 11470956 13142931))) (.lf 17712670 17712670))) (.spC (.spT (.lf 23024355 23024355) (.lf 23652667 27140762)) (.spT (.lf 22986306 22986306) (.lf 23629591 27106149))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11096016 11096016) (.lf 11454153 13124404)) (.spT (.lf 11079702 11079702) (.lf 11454153 13102163))) (.lf 17677194 17677194)) (.spT (.spC (.spT (.lf 11063461 11063461) (.lf 11431749 13095892)) (.spT (.lf 11047293 11047293) (.lf 11409551 13062595))) (.lf 17642075 17642075))) (.spC (.spT (.lf 22948670 22948670) (.lf 23595055 27062714)) (.spT (.lf 22911440 22911440) (.lf 23560543 27016698)))) (.spT (.spC (.spT (.spC (.spT (.lf 11031196 11031196) (.lf 11403918 13060237)) (.spT (.lf 11015171 11015171) (.lf 11392846 13027022))) (.lf 17607307 17607307)) (.spT (.spC (.spT (.lf 10999217 10999217) (.lf 11381601 13009735)) (.spT (.lf 10983333 10983333) (.lf 11359501 12993160))) (.lf 17572886 17572886))) (.spC (.spT (.lf 22874613 22874613) (.lf 23537445 26983994)) (.spT (.lf 22838182 22838182) (.lf 23503067 26926698)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩) (by decide +kernel) c4_B2b_sub_67_p0 c4_B2b_sub_67_p1) c4_B2b_sub_67_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩) (by decide +kernel) c4_B2b_sub_67_p3 c4_B2b_sub_67_p4) c4_B2b_sub_67_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩) (by decide +kernel) c4_B2b_sub_67_p6 c4_B2b_sub_67_p7) c4_B2b_sub_67_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩) (by decide +kernel) c4_B2b_sub_67_p9 c4_B2b_sub_67_p10) c4_B2b_sub_67_p11)))

private theorem c4_B2b_sub_68_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10967519 10967519) (.lf 11339214 12973170)) (.spT (.lf 10951775 10951775) (.lf 11333699 12956625))) (.lf 17538807 17538807)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_68_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10936100 10936100) (.lf 11316894 12943354)) (.spT (.lf 10920493 10920493) (.lf 11300397 12921358))) (.lf 17505067 17505067)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_68_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22802142 22802142) (.lf 23472397 26891299)) (.spT (.lf 22766489 22766489) (.lf 23426687 26845589))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_68_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10904955 10904955) (.lf 11289448 12902265)) (.spT (.lf 10889485 10889485) (.lf 11278466 12891283))) (.lf 17471660 17471660)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_68_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10874082 10874082) (.lf 11261765 12869973)) (.spT (.lf 10858746 10858746) (.lf 11250810 12853540))) (.lf 17438582 17438582)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_68_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22731218 22731218) (.lf 23403765 26804733)) (.spT (.lf 22696324 22696324) (.lf 23380976 26759156))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_68_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10843477 10843477) (.lf 11236204 12834419)) (.spT (.lf 10828274 10828274) (.lf 11225263 12823478))) (.lf 17405830 17405830)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_68_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10813136 10813136) (.lf 11208927 12800026)) (.spT (.lf 10798064 10798064) (.lf 11192547 12778187))) (.lf 17373400 17373400)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_68_p8 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22661801 22661801) (.lf 23343078 26712149)) (.spT (.lf 22627646 22627646) (.lf 23320226 26677871))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_68_p9 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10783057 10783057) (.lf 11186952 12770716)) (.spT (.lf 10768114 10768114) (.lf 11165145 12748909))) (.lf 17341286 17341286)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_68_p10 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10753235 10753235) (.lf 11154369 12731378)) (.spT (.lf 10738420 10738420) (.lf 11143497 12715071))) (.lf 17309486 17309486)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_68_p11 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22593853 22593853) (.lf 23297569 26634759)) (.spT (.lf 22560419 22560419) (.lf 23274795 26600599))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_68 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10967519 10967519) (.lf 11339214 12973170)) (.spT (.lf 10951775 10951775) (.lf 11333699 12956625))) (.lf 17538807 17538807)) (.spT (.spC (.spT (.lf 10936100 10936100) (.lf 11316894 12943354)) (.spT (.lf 10920493 10920493) (.lf 11300397 12921358))) (.lf 17505067 17505067))) (.spC (.spT (.lf 22802142 22802142) (.lf 23472397 26891299)) (.spT (.lf 22766489 22766489) (.lf 23426687 26845589)))) (.spT (.spC (.spT (.spC (.spT (.lf 10904955 10904955) (.lf 11289448 12902265)) (.spT (.lf 10889485 10889485) (.lf 11278466 12891283))) (.lf 17471660 17471660)) (.spT (.spC (.spT (.lf 10874082 10874082) (.lf 11261765 12869973)) (.spT (.lf 10858746 10858746) (.lf 11250810 12853540))) (.lf 17438582 17438582))) (.spC (.spT (.lf 22731218 22731218) (.lf 23403765 26804733)) (.spT (.lf 22696324 22696324) (.lf 23380976 26759156))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10843477 10843477) (.lf 11236204 12834419)) (.spT (.lf 10828274 10828274) (.lf 11225263 12823478))) (.lf 17405830 17405830)) (.spT (.spC (.spT (.lf 10813136 10813136) (.lf 11208927 12800026)) (.spT (.lf 10798064 10798064) (.lf 11192547 12778187))) (.lf 17373400 17373400))) (.spC (.spT (.lf 22661801 22661801) (.lf 23343078 26712149)) (.spT (.lf 22627646 22627646) (.lf 23320226 26677871)))) (.spT (.spC (.spT (.spC (.spT (.lf 10783057 10783057) (.lf 11186952 12770716)) (.spT (.lf 10768114 10768114) (.lf 11165145 12748909))) (.lf 17341286 17341286)) (.spT (.spC (.spT (.lf 10753235 10753235) (.lf 11154369 12731378)) (.spT (.lf 10738420 10738420) (.lf 11143497 12715071))) (.lf 17309486 17309486))) (.spC (.spT (.lf 22593853 22593853) (.lf 23297569 26634759)) (.spT (.lf 22560419 22560419) (.lf 23274795 26600599)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩) (by decide +kernel) c4_B2b_sub_68_p0 c4_B2b_sub_68_p1) c4_B2b_sub_68_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩) (by decide +kernel) c4_B2b_sub_68_p3 c4_B2b_sub_68_p4) c4_B2b_sub_68_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩) (by decide +kernel) c4_B2b_sub_68_p6 c4_B2b_sub_68_p7) c4_B2b_sub_68_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩) (by decide +kernel) c4_B2b_sub_68_p9 c4_B2b_sub_68_p10) c4_B2b_sub_68_p11)))

private theorem c4_B2b_sub_69_p0 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10723668 10723668) (.lf 11127188 12698060)) (.spT (.lf 10708980 10708980) (.lf 11121763 12687209))) (.lf 17277995 17277995)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_69_p1 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10694353 10694353) (.lf 11100125 12666253)) (.spT (.lf 10679789 10679789) (.lf 11089296 12650009))) (.lf 17246810 17246810)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_69_p2 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22527339 22527339) (.lf 23229511 26555756)) (.spT (.lf 22494608 22494608) (.lf 23206804 26521695))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_69_p3 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10665287 10665287) (.lf 11073030 12627646)) (.spT (.lf 10650846 10650846) (.lf 11062217 12616833))) (.lf 17215927 17215927)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_69_p4 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10636466 10636466) (.lf 11056863 12605756)) (.spT (.lf 10622146 10622146) (.lf 11040682 12584182))) (.lf 17185342 17185342)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_69_p5 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22462222 22462222) (.lf 23184179 26481816)) (.spT (.lf 22430177 22430177) (.lf 23150202 26436512))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_69_p6 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10607887 10607887) (.lf 11024572 12565209)) (.spT (.lf 10593688 10593688) (.lf 11013806 12554443))) (.lf 17155052 17155052)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_69_p7 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10579548 10579548) (.lf 11003082 12537846)) (.spT (.lf 10565467 10565467) (.lf 10981591 12527101))) (.lf 17125052 17125052)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_69_p8 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22398469 22398469) (.lf 23127792 26405175)) (.spT (.lf 22367094 22367094) (.lf 23093930 26360025))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_69_p9 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10551445 10551445) (.lf 10976245 12501588)) (.spT (.lf 10537482 10537482) (.lf 10965515 12480129))) (.lf 17095340 17095340)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_69_p10 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10523577 10523577) (.lf 10954817 12474299)) (.spT (.lf 10509729 10509729) (.lf 10944109 12463591))) (.lf 17065912 17065912)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_69_p11 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22336047 22336047) (.lf 23071399 26329593)) (.spT (.lf 22305325 22305325) (.lf 23048869 26295797))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_69 :
    evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10723668 10723668) (.lf 11127188 12698060)) (.spT (.lf 10708980 10708980) (.lf 11121763 12687209))) (.lf 17277995 17277995)) (.spT (.spC (.spT (.lf 10694353 10694353) (.lf 11100125 12666253)) (.spT (.lf 10679789 10679789) (.lf 11089296 12650009))) (.lf 17246810 17246810))) (.spC (.spT (.lf 22527339 22527339) (.lf 23229511 26555756)) (.spT (.lf 22494608 22494608) (.lf 23206804 26521695)))) (.spT (.spC (.spT (.spC (.spT (.lf 10665287 10665287) (.lf 11073030 12627646)) (.spT (.lf 10650846 10650846) (.lf 11062217 12616833))) (.lf 17215927 17215927)) (.spT (.spC (.spT (.lf 10636466 10636466) (.lf 11056863 12605756)) (.spT (.lf 10622146 10622146) (.lf 11040682 12584182))) (.lf 17185342 17185342))) (.spC (.spT (.lf 22462222 22462222) (.lf 23184179 26481816)) (.spT (.lf 22430177 22430177) (.lf 23150202 26436512))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10607887 10607887) (.lf 11024572 12565209)) (.spT (.lf 10593688 10593688) (.lf 11013806 12554443))) (.lf 17155052 17155052)) (.spT (.spC (.spT (.lf 10579548 10579548) (.lf 11003082 12537846)) (.spT (.lf 10565467 10565467) (.lf 10981591 12527101))) (.lf 17125052 17125052))) (.spC (.spT (.lf 22398469 22398469) (.lf 23127792 26405175)) (.spT (.lf 22367094 22367094) (.lf 23093930 26360025)))) (.spT (.spC (.spT (.spC (.spT (.lf 10551445 10551445) (.lf 10976245 12501588)) (.spT (.lf 10537482 10537482) (.lf 10965515 12480129))) (.lf 17095340 17095340)) (.spT (.spC (.spT (.lf 10523577 10523577) (.lf 10954817 12474299)) (.spT (.lf 10509729 10509729) (.lf 10944109 12463591))) (.lf 17065912 17065912))) (.spC (.spT (.lf 22336047 22336047) (.lf 23071399 26329593)) (.spT (.lf 22305325 22305325) (.lf 23048869 26295797)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216680167013402119590643761152, 0, true⟩) (by decide +kernel) c4_B2b_sub_69_p0 c4_B2b_sub_69_p1) c4_B2b_sub_69_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216757538265857455857824956416, 0, true⟩) (by decide +kernel) c4_B2b_sub_69_p3 c4_B2b_sub_69_p4) c4_B2b_sub_69_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216834909518312792125006151680, 0, true⟩) (by decide +kernel) c4_B2b_sub_69_p6 c4_B2b_sub_69_p7) c4_B2b_sub_69_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216912280770768128392187346944, 0, true⟩) (by decide +kernel) c4_B2b_sub_69_p9 c4_B2b_sub_69_p10) c4_B2b_sub_69_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11229205 11229205) (.lf 11569049 13280199)) (.spT (.lf 11212292 11212292) (.lf 11569049 13257559))) (.lf 17821280 17821280)) (.spT (.spC (.spT (.lf 11195454 11195454) (.lf 11546475 13232176)) (.spT (.lf 11178694 11178694) (.lf 11535177 13215229))) (.lf 17784707 17784707))) (.spC (.spT (.lf 23101712 23101712) (.lf 23722097 27249111)) (.spT (.lf 23062822 23062822) (.lf 23698954 27202824)))) (.spT (.spC (.spT (.spC (.spT (.lf 11162009 11162009) (.lf 11523934 13197355)) (.spT (.lf 11145399 11145399) (.lf 11501382 13186079))) (.lf 17748506 17748506)) (.spT (.spC (.spT (.lf 11128864 11128864) (.lf 11482104 13154079)) (.spT (.lf 11112403 11112403) (.lf 11470956 13142931))) (.lf 17712670 17712670))) (.spC (.spT (.lf 23024355 23024355) (.lf 23652667 27140762)) (.spT (.lf 22986306 22986306) (.lf 23629591 27106149))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11096016 11096016) (.lf 11454153 13124404)) (.spT (.lf 11079702 11079702) (.lf 11454153 13102163))) (.lf 17677194 17677194)) (.spT (.spC (.spT (.lf 11063461 11063461) (.lf 11431749 13095892)) (.spT (.lf 11047293 11047293) (.lf 11409551 13062595))) (.lf 17642075 17642075))) (.spC (.spT (.lf 22948670 22948670) (.lf 23595055 27062714)) (.spT (.lf 22911440 22911440) (.lf 23560543 27016698)))) (.spT (.spC (.spT (.spC (.spT (.lf 11031196 11031196) (.lf 11403918 13060237)) (.spT (.lf 11015171 11015171) (.lf 11392846 13027022))) (.lf 17607307 17607307)) (.spT (.spC (.spT (.lf 10999217 10999217) (.lf 11381601 13009735)) (.spT (.lf 10983333 10983333) (.lf 11359501 12993160))) (.lf 17572886 17572886))) (.spC (.spT (.lf 22874613 22874613) (.lf 23537445 26983994)) (.spT (.lf 22838182 22838182) (.lf 23503067 26926698)))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10967519 10967519) (.lf 11339214 12973170)) (.spT (.lf 10951775 10951775) (.lf 11333699 12956625))) (.lf 17538807 17538807)) (.spT (.spC (.spT (.lf 10936100 10936100) (.lf 11316894 12943354)) (.spT (.lf 10920493 10920493) (.lf 11300397 12921358))) (.lf 17505067 17505067))) (.spC (.spT (.lf 22802142 22802142) (.lf 23472397 26891299)) (.spT (.lf 22766489 22766489) (.lf 23426687 26845589)))) (.spT (.spC (.spT (.spC (.spT (.lf 10904955 10904955) (.lf 11289448 12902265)) (.spT (.lf 10889485 10889485) (.lf 11278466 12891283))) (.lf 17471660 17471660)) (.spT (.spC (.spT (.lf 10874082 10874082) (.lf 11261765 12869973)) (.spT (.lf 10858746 10858746) (.lf 11250810 12853540))) (.lf 17438582 17438582))) (.spC (.spT (.lf 22731218 22731218) (.lf 23403765 26804733)) (.spT (.lf 22696324 22696324) (.lf 23380976 26759156))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10843477 10843477) (.lf 11236204 12834419)) (.spT (.lf 10828274 10828274) (.lf 11225263 12823478))) (.lf 17405830 17405830)) (.spT (.spC (.spT (.lf 10813136 10813136) (.lf 11208927 12800026)) (.spT (.lf 10798064 10798064) (.lf 11192547 12778187))) (.lf 17373400 17373400))) (.spC (.spT (.lf 22661801 22661801) (.lf 23343078 26712149)) (.spT (.lf 22627646 22627646) (.lf 23320226 26677871)))) (.spT (.spC (.spT (.spC (.spT (.lf 10783057 10783057) (.lf 11186952 12770716)) (.spT (.lf 10768114 10768114) (.lf 11165145 12748909))) (.lf 17341286 17341286)) (.spT (.spC (.spT (.lf 10753235 10753235) (.lf 11154369 12731378)) (.spT (.lf 10738420 10738420) (.lf 11143497 12715071))) (.lf 17309486 17309486))) (.spC (.spT (.lf 22593853 22593853) (.lf 23297569 26634759)) (.spT (.lf 22560419 22560419) (.lf 23274795 26600599)))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10723668 10723668) (.lf 11127188 12698060)) (.spT (.lf 10708980 10708980) (.lf 11121763 12687209))) (.lf 17277995 17277995)) (.spT (.spC (.spT (.lf 10694353 10694353) (.lf 11100125 12666253)) (.spT (.lf 10679789 10679789) (.lf 11089296 12650009))) (.lf 17246810 17246810))) (.spC (.spT (.lf 22527339 22527339) (.lf 23229511 26555756)) (.spT (.lf 22494608 22494608) (.lf 23206804 26521695)))) (.spT (.spC (.spT (.spC (.spT (.lf 10665287 10665287) (.lf 11073030 12627646)) (.spT (.lf 10650846 10650846) (.lf 11062217 12616833))) (.lf 17215927 17215927)) (.spT (.spC (.spT (.lf 10636466 10636466) (.lf 11056863 12605756)) (.spT (.lf 10622146 10622146) (.lf 11040682 12584182))) (.lf 17185342 17185342))) (.spC (.spT (.lf 22462222 22462222) (.lf 23184179 26481816)) (.spT (.lf 22430177 22430177) (.lf 23150202 26436512))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10607887 10607887) (.lf 11024572 12565209)) (.spT (.lf 10593688 10593688) (.lf 11013806 12554443))) (.lf 17155052 17155052)) (.spT (.spC (.spT (.lf 10579548 10579548) (.lf 11003082 12537846)) (.spT (.lf 10565467 10565467) (.lf 10981591 12527101))) (.lf 17125052 17125052))) (.spC (.spT (.lf 22398469 22398469) (.lf 23127792 26405175)) (.spT (.lf 22367094 22367094) (.lf 23093930 26360025)))) (.spT (.spC (.spT (.spC (.spT (.lf 10551445 10551445) (.lf 10976245 12501588)) (.spT (.lf 10537482 10537482) (.lf 10965515 12480129))) (.lf 17095340 17095340)) (.spT (.spC (.spT (.lf 10523577 10523577) (.lf 10954817 12474299)) (.spT (.lf 10509729 10509729) (.lf 10944109 12463591))) (.lf 17065912 17065912))) (.spC (.spT (.lf 22336047 22336047) (.lf 23071399 26329593)) (.spT (.lf 22305325 22305325) (.lf 23048869 26295797)))))) = true) :=
  ⟨c4_B2b_sub_67, c4_B2b_sub_68, c4_B2b_sub_69⟩
