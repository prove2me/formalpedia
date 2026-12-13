-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:18:15.431911+00:00
-- url     : https://prove2.me/submissions/3e4cc4b2-1d66-4432-a984-50c0aa3c7a8e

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

private theorem c4_B7_sub_37_p0 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12269199 19139500) (.lf 14407866 22516343)) (.spT (.lf 12121126 18952957) (.lf 14365779 22432169))) (.lf 18763466 29335908)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p1 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12085661 18881357) (.lf 14323746 22350390)) (.spT (.lf 12106077 18863453) (.lf 14281823 22266543))) (.lf 18690314 29171316)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p2 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12023954 18751122) (.lf 14250612 22202442)) (.spT (.lf 11988864 18678019) (.lf 14209024 22119267))) (.lf 18635700 29034859)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p3 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11953775 18611170) (.lf 14167437 22042346)) (.spT (.lf 11918822 18517667) (.lf 14126012 21966400))) (.lf 18563046 28889551)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p4 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11889699 18427515) (.lf 14091495 21895344)) (.spT (.lf 11811540 18358601) (.lf 14063973 21819657))) (.lf 18499604 28753550)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p5 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11822891 18306187) (.lf 14012316 21754530)) (.spT (.lf 11745238 18217368) (.lf 13985028 21686311))) (.lf 18436465 28627273)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p6 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11710839 18171955) (.lf 13944069 21603503)) (.spT (.lf 11682276 18064770) (.lf 13910059 21542285))) (.lf 18382470 28483325)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p7 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11656074 18004051) (.lf 13878861 21473767)) (.spT (.lf 11622075 17939954) (.lf 13838378 21399548))) (.lf 18328720 28357909)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p8 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11594094 17884384) (.lf 13805060 21335649)) (.spT (.lf 11517672 17770015) (.lf 13778150 21268373))) (.lf 18275681 28233508)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p9 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11483995 17716465) (.lf 13737863 21204594)) (.spT (.lf 11461565 17656198) (.lf 13711031 21137515))) (.lf 18222243 28126633)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p10 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11430032 17601925) (.lf 13673310 21073664)) (.spT (.lf 11402222 17543835) (.lf 13640041 21007127))) (.lf 18168979 28002361)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p11 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11379941 17493435) (.lf 13613388 20949960)) (.spT (.lf 11352212 17389102) (.lf 13580217 20890252))) (.lf 18115801 27878280)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p12 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11324482 17334405) (.lf 13547044 20827002)) (.spT (.lf 11302364 17281694) (.lf 13520585 20767469))) (.lf 18062726 27772509)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p13 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11222112 17231347) (.lf 13487608 20708621)) (.spT (.lf 11200161 17178789) (.lf 13461227 20649262))) (.lf 18009859 27666775)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p14 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11169186 17079217) (.lf 13423998 20592529)) (.spT (.lf 11147392 17020589) (.lf 13397805 20527046))) (.lf 17974821 27561557)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_37_p15 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11073429 16975523) (.lf 13371688 20475144)) (.spT (.lf 11051801 16923596) (.lf 13345572 20416382))) (.lf 17922263 27456441)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_37 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12269199 19139500) (.lf 14407866 22516343)) (.spT (.lf 12121126 18952957) (.lf 14365779 22432169))) (.lf 18763466 29335908)) (.spT (.spC (.spT (.lf 12085661 18881357) (.lf 14323746 22350390)) (.spT (.lf 12106077 18863453) (.lf 14281823 22266543))) (.lf 18690314 29171316))) (.spC (.spT (.spC (.spT (.lf 12023954 18751122) (.lf 14250612 22202442)) (.spT (.lf 11988864 18678019) (.lf 14209024 22119267))) (.lf 18635700 29034859)) (.spT (.spC (.spT (.lf 11953775 18611170) (.lf 14167437 22042346)) (.spT (.lf 11918822 18517667) (.lf 14126012 21966400))) (.lf 18563046 28889551)))) (.spC (.spC (.spT (.spC (.spT (.lf 11889699 18427515) (.lf 14091495 21895344)) (.spT (.lf 11811540 18358601) (.lf 14063973 21819657))) (.lf 18499604 28753550)) (.spT (.spC (.spT (.lf 11822891 18306187) (.lf 14012316 21754530)) (.spT (.lf 11745238 18217368) (.lf 13985028 21686311))) (.lf 18436465 28627273))) (.spC (.spT (.spC (.spT (.lf 11710839 18171955) (.lf 13944069 21603503)) (.spT (.lf 11682276 18064770) (.lf 13910059 21542285))) (.lf 18382470 28483325)) (.spT (.spC (.spT (.lf 11656074 18004051) (.lf 13878861 21473767)) (.spT (.lf 11622075 17939954) (.lf 13838378 21399548))) (.lf 18328720 28357909))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11594094 17884384) (.lf 13805060 21335649)) (.spT (.lf 11517672 17770015) (.lf 13778150 21268373))) (.lf 18275681 28233508)) (.spT (.spC (.spT (.lf 11483995 17716465) (.lf 13737863 21204594)) (.spT (.lf 11461565 17656198) (.lf 13711031 21137515))) (.lf 18222243 28126633))) (.spC (.spT (.spC (.spT (.lf 11430032 17601925) (.lf 13673310 21073664)) (.spT (.lf 11402222 17543835) (.lf 13640041 21007127))) (.lf 18168979 28002361)) (.spT (.spC (.spT (.lf 11379941 17493435) (.lf 13613388 20949960)) (.spT (.lf 11352212 17389102) (.lf 13580217 20890252))) (.lf 18115801 27878280)))) (.spC (.spC (.spT (.spC (.spT (.lf 11324482 17334405) (.lf 13547044 20827002)) (.spT (.lf 11302364 17281694) (.lf 13520585 20767469))) (.lf 18062726 27772509)) (.spT (.spC (.spT (.lf 11222112 17231347) (.lf 13487608 20708621)) (.spT (.lf 11200161 17178789) (.lf 13461227 20649262))) (.lf 18009859 27666775))) (.spC (.spT (.spC (.spT (.lf 11169186 17079217) (.lf 13423998 20592529)) (.spT (.lf 11147392 17020589) (.lf 13397805 20527046))) (.lf 17974821 27561557)) (.spT (.spC (.spT (.lf 11073429 16975523) (.lf 13371688 20475144)) (.spT (.lf 11051801 16923596) (.lf 13345572 20416382))) (.lf 17922263 27456441)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩) (by decide +kernel) c4_B7_sub_37_p0 c4_B7_sub_37_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩) (by decide +kernel) c4_B7_sub_37_p2 c4_B7_sub_37_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) c4_B7_sub_37_p4 c4_B7_sub_37_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) c4_B7_sub_37_p6 c4_B7_sub_37_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) c4_B7_sub_37_p8 c4_B7_sub_37_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) c4_B7_sub_37_p10 c4_B7_sub_37_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) c4_B7_sub_37_p12 c4_B7_sub_37_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) c4_B7_sub_37_p14 c4_B7_sub_37_p15))))

private theorem c4_B7_sub_38_p0 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11027226 16877144) (.lf 13315895 20362163)) (.spT (.lf 11005772 16825634) (.lf 13289989 20303874))) (.lf 17871606 27336783)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p1 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10970098 16737291) (.lf 13246911 20256002)) (.spT (.lf 10922639 16691975) (.lf 13220783 20203746))) (.lf 17836735 27249604)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p2 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10886386 16637556) (.lf 13208127 20145965)) (.spT (.lf 10864914 16592373) (.lf 13182075 20093862))) (.lf 17784512 27145143)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p3 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10836793 16495219) (.lf 13147958 20039004)) (.spT (.lf 10815586 16450694) (.lf 13122228 19987545))) (.lf 17749811 27049714)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p4 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10785683 16403329) (.lf 13085948 19930401)) (.spT (.lf 10724144 16304867) (.lf 13073243 19879582))) (.lf 17715362 26963456)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p5 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10703240 16319686) (.lf 13047759 19836465)) (.spT (.lf 10672035 16266539) (.lf 13009719 19773065))) (.lf 17680829 26868490)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p6 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10661552 16179130) (.lf 12996940 19732981)) (.spT (.lf 10640810 16135473) (.lf 12971654 19682409))) (.lf 17629097 26782360)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p7 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10620047 16096830) (.lf 12946343 19636846)) (.spT (.lf 10599345 16053258) (.lf 12921107 19586373))) (.lf 17594699 26696365)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p8 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10553474 15988121) (.lf 12895891 19539529)) (.spT (.lf 10538014 15942949) (.lf 12877001 19489154))) (.lf 17560363 26610458)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p9 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10497482 15876397) (.lf 12858160 19442527)) (.spT (.lf 10476959 15845662) (.lf 12833021 19404820))) (.lf 17526099 26524797)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p10 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10456516 15802066) (.lf 12807981 19354280)) (.spT (.lf 10436033 15758846) (.lf 12782892 19304101))) (.lf 17491901 26447820)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p11 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10420781 15723940) (.lf 12764210 19264014)) (.spT (.lf 10405449 15660435) (.lf 12745430 19220194))) (.lf 17457771 26362494)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p12 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10360340 15604895) (.lf 12720609 19182566)) (.spT (.lf 10339986 15561941) (.lf 12695618 19132583))) (.lf 17423773 26285965)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p13 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10324839 15526035) (.lf 12677021 19091447)) (.spT (.lf 10289941 15492112) (.lf 12664543 19054015))) (.lf 17398250 26209396)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p14 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10259755 15427870) (.lf 12627391 19003986)) (.spT (.lf 10259755 15378301) (.lf 12627391 18979080))) (.lf 17364318 26132959)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_38_p15 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10224527 15333342) (.lf 12584033 18921758)) (.spT (.lf 10175371 15296038) (.lf 12584033 18884454))) (.lf 17338895 26065163)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_38 :
    evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11027226 16877144) (.lf 13315895 20362163)) (.spT (.lf 11005772 16825634) (.lf 13289989 20303874))) (.lf 17871606 27336783)) (.spT (.spC (.spT (.lf 10970098 16737291) (.lf 13246911 20256002)) (.spT (.lf 10922639 16691975) (.lf 13220783 20203746))) (.lf 17836735 27249604))) (.spC (.spT (.spC (.spT (.lf 10886386 16637556) (.lf 13208127 20145965)) (.spT (.lf 10864914 16592373) (.lf 13182075 20093862))) (.lf 17784512 27145143)) (.spT (.spC (.spT (.lf 10836793 16495219) (.lf 13147958 20039004)) (.spT (.lf 10815586 16450694) (.lf 13122228 19987545))) (.lf 17749811 27049714)))) (.spC (.spC (.spT (.spC (.spT (.lf 10785683 16403329) (.lf 13085948 19930401)) (.spT (.lf 10724144 16304867) (.lf 13073243 19879582))) (.lf 17715362 26963456)) (.spT (.spC (.spT (.lf 10703240 16319686) (.lf 13047759 19836465)) (.spT (.lf 10672035 16266539) (.lf 13009719 19773065))) (.lf 17680829 26868490))) (.spC (.spT (.spC (.spT (.lf 10661552 16179130) (.lf 12996940 19732981)) (.spT (.lf 10640810 16135473) (.lf 12971654 19682409))) (.lf 17629097 26782360)) (.spT (.spC (.spT (.lf 10620047 16096830) (.lf 12946343 19636846)) (.spT (.lf 10599345 16053258) (.lf 12921107 19586373))) (.lf 17594699 26696365))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10553474 15988121) (.lf 12895891 19539529)) (.spT (.lf 10538014 15942949) (.lf 12877001 19489154))) (.lf 17560363 26610458)) (.spT (.spC (.spT (.lf 10497482 15876397) (.lf 12858160 19442527)) (.spT (.lf 10476959 15845662) (.lf 12833021 19404820))) (.lf 17526099 26524797))) (.spC (.spT (.spC (.spT (.lf 10456516 15802066) (.lf 12807981 19354280)) (.spT (.lf 10436033 15758846) (.lf 12782892 19304101))) (.lf 17491901 26447820)) (.spT (.spC (.spT (.lf 10420781 15723940) (.lf 12764210 19264014)) (.spT (.lf 10405449 15660435) (.lf 12745430 19220194))) (.lf 17457771 26362494)))) (.spC (.spC (.spT (.spC (.spT (.lf 10360340 15604895) (.lf 12720609 19182566)) (.spT (.lf 10339986 15561941) (.lf 12695618 19132583))) (.lf 17423773 26285965)) (.spT (.spC (.spT (.lf 10324839 15526035) (.lf 12677021 19091447)) (.spT (.lf 10289941 15492112) (.lf 12664543 19054015))) (.lf 17398250 26209396))) (.spC (.spT (.spC (.spT (.lf 10259755 15427870) (.lf 12627391 19003986)) (.spT (.lf 10259755 15378301) (.lf 12627391 18979080))) (.lf 17364318 26132959)) (.spT (.spC (.spT (.lf 10224527 15333342) (.lf 12584033 18921758)) (.spT (.lf 10175371 15296038) (.lf 12584033 18884454))) (.lf 17338895 26065163)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) c4_B7_sub_38_p0 c4_B7_sub_38_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) c4_B7_sub_38_p2 c4_B7_sub_38_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) c4_B7_sub_38_p4 c4_B7_sub_38_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) c4_B7_sub_38_p6 c4_B7_sub_38_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) c4_B7_sub_38_p8 c4_B7_sub_38_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) c4_B7_sub_38_p10 c4_B7_sub_38_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) c4_B7_sub_38_p12 c4_B7_sub_38_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) c4_B7_sub_38_p14 c4_B7_sub_38_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12269199 19139500) (.lf 14407866 22516343)) (.spT (.lf 12121126 18952957) (.lf 14365779 22432169))) (.lf 18763466 29335908)) (.spT (.spC (.spT (.lf 12085661 18881357) (.lf 14323746 22350390)) (.spT (.lf 12106077 18863453) (.lf 14281823 22266543))) (.lf 18690314 29171316))) (.spC (.spT (.spC (.spT (.lf 12023954 18751122) (.lf 14250612 22202442)) (.spT (.lf 11988864 18678019) (.lf 14209024 22119267))) (.lf 18635700 29034859)) (.spT (.spC (.spT (.lf 11953775 18611170) (.lf 14167437 22042346)) (.spT (.lf 11918822 18517667) (.lf 14126012 21966400))) (.lf 18563046 28889551)))) (.spC (.spC (.spT (.spC (.spT (.lf 11889699 18427515) (.lf 14091495 21895344)) (.spT (.lf 11811540 18358601) (.lf 14063973 21819657))) (.lf 18499604 28753550)) (.spT (.spC (.spT (.lf 11822891 18306187) (.lf 14012316 21754530)) (.spT (.lf 11745238 18217368) (.lf 13985028 21686311))) (.lf 18436465 28627273))) (.spC (.spT (.spC (.spT (.lf 11710839 18171955) (.lf 13944069 21603503)) (.spT (.lf 11682276 18064770) (.lf 13910059 21542285))) (.lf 18382470 28483325)) (.spT (.spC (.spT (.lf 11656074 18004051) (.lf 13878861 21473767)) (.spT (.lf 11622075 17939954) (.lf 13838378 21399548))) (.lf 18328720 28357909))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11594094 17884384) (.lf 13805060 21335649)) (.spT (.lf 11517672 17770015) (.lf 13778150 21268373))) (.lf 18275681 28233508)) (.spT (.spC (.spT (.lf 11483995 17716465) (.lf 13737863 21204594)) (.spT (.lf 11461565 17656198) (.lf 13711031 21137515))) (.lf 18222243 28126633))) (.spC (.spT (.spC (.spT (.lf 11430032 17601925) (.lf 13673310 21073664)) (.spT (.lf 11402222 17543835) (.lf 13640041 21007127))) (.lf 18168979 28002361)) (.spT (.spC (.spT (.lf 11379941 17493435) (.lf 13613388 20949960)) (.spT (.lf 11352212 17389102) (.lf 13580217 20890252))) (.lf 18115801 27878280)))) (.spC (.spC (.spT (.spC (.spT (.lf 11324482 17334405) (.lf 13547044 20827002)) (.spT (.lf 11302364 17281694) (.lf 13520585 20767469))) (.lf 18062726 27772509)) (.spT (.spC (.spT (.lf 11222112 17231347) (.lf 13487608 20708621)) (.spT (.lf 11200161 17178789) (.lf 13461227 20649262))) (.lf 18009859 27666775))) (.spC (.spT (.spC (.spT (.lf 11169186 17079217) (.lf 13423998 20592529)) (.spT (.lf 11147392 17020589) (.lf 13397805 20527046))) (.lf 17974821 27561557)) (.spT (.spC (.spT (.lf 11073429 16975523) (.lf 13371688 20475144)) (.spT (.lf 11051801 16923596) (.lf 13345572 20416382))) (.lf 17922263 27456441)))))) = true) ∧
    (evalC4Tree fn4_B7_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11027226 16877144) (.lf 13315895 20362163)) (.spT (.lf 11005772 16825634) (.lf 13289989 20303874))) (.lf 17871606 27336783)) (.spT (.spC (.spT (.lf 10970098 16737291) (.lf 13246911 20256002)) (.spT (.lf 10922639 16691975) (.lf 13220783 20203746))) (.lf 17836735 27249604))) (.spC (.spT (.spC (.spT (.lf 10886386 16637556) (.lf 13208127 20145965)) (.spT (.lf 10864914 16592373) (.lf 13182075 20093862))) (.lf 17784512 27145143)) (.spT (.spC (.spT (.lf 10836793 16495219) (.lf 13147958 20039004)) (.spT (.lf 10815586 16450694) (.lf 13122228 19987545))) (.lf 17749811 27049714)))) (.spC (.spC (.spT (.spC (.spT (.lf 10785683 16403329) (.lf 13085948 19930401)) (.spT (.lf 10724144 16304867) (.lf 13073243 19879582))) (.lf 17715362 26963456)) (.spT (.spC (.spT (.lf 10703240 16319686) (.lf 13047759 19836465)) (.spT (.lf 10672035 16266539) (.lf 13009719 19773065))) (.lf 17680829 26868490))) (.spC (.spT (.spC (.spT (.lf 10661552 16179130) (.lf 12996940 19732981)) (.spT (.lf 10640810 16135473) (.lf 12971654 19682409))) (.lf 17629097 26782360)) (.spT (.spC (.spT (.lf 10620047 16096830) (.lf 12946343 19636846)) (.spT (.lf 10599345 16053258) (.lf 12921107 19586373))) (.lf 17594699 26696365))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10553474 15988121) (.lf 12895891 19539529)) (.spT (.lf 10538014 15942949) (.lf 12877001 19489154))) (.lf 17560363 26610458)) (.spT (.spC (.spT (.lf 10497482 15876397) (.lf 12858160 19442527)) (.spT (.lf 10476959 15845662) (.lf 12833021 19404820))) (.lf 17526099 26524797))) (.spC (.spT (.spC (.spT (.lf 10456516 15802066) (.lf 12807981 19354280)) (.spT (.lf 10436033 15758846) (.lf 12782892 19304101))) (.lf 17491901 26447820)) (.spT (.spC (.spT (.lf 10420781 15723940) (.lf 12764210 19264014)) (.spT (.lf 10405449 15660435) (.lf 12745430 19220194))) (.lf 17457771 26362494)))) (.spC (.spC (.spT (.spC (.spT (.lf 10360340 15604895) (.lf 12720609 19182566)) (.spT (.lf 10339986 15561941) (.lf 12695618 19132583))) (.lf 17423773 26285965)) (.spT (.spC (.spT (.lf 10324839 15526035) (.lf 12677021 19091447)) (.spT (.lf 10289941 15492112) (.lf 12664543 19054015))) (.lf 17398250 26209396))) (.spC (.spT (.spC (.spT (.lf 10259755 15427870) (.lf 12627391 19003986)) (.spT (.lf 10259755 15378301) (.lf 12627391 18979080))) (.lf 17364318 26132959)) (.spT (.spC (.spT (.lf 10224527 15333342) (.lf 12584033 18921758)) (.spT (.lf 10175371 15296038) (.lf 12584033 18884454))) (.lf 17338895 26065163)))))) = true) :=
  ⟨c4_B7_sub_37, c4_B7_sub_38⟩
