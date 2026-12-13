-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:38:04.792786+00:00
-- url     : https://prove2.me/submissions/a5c3551f-8174-4a64-96cf-fe07e5bac01f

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

private theorem c4_B3_sub_27_p0 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14699181 14699181) (.lf 15113319 18954861)) (.spT (.lf 14635060 14635060) (.lf 15061838 18888671))) (.lf 19376032 24321328)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p1 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14571725 14571725) (.lf 15003146 18810195)) (.spT (.lf 14509160 14509160) (.lf 14959234 18744328))) (.lf 19281699 24189262)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p2 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14447352 14447352) (.lf 14900756 18675556)) (.spT (.lf 14386287 14386287) (.lf 14857059 18610010))) (.lf 19187550 24057489)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p3 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14325952 14325952) (.lf 14811385 18542060)) (.spT (.lf 14266334 14266334) (.lf 14753697 18469950))) (.lf 26541259 26541259)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p4 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14207420 14207420) (.lf 14711097 18411340)) (.spT (.lf 14149199 14149199) (.lf 14667998 18346691))) (.lf 26443347 26443347)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p5 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14091656 14091656) (.lf 14618900 18285743)) (.spT (.lf 14034782 14034782) (.lf 14562292 18214984))) (.lf 26348074 26348074)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p6 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13978565 13978565) (.lf 14519698 18159369)) (.spT (.lf 13922992 13922992) (.lf 14477449 18088954))) (.lf 26255348 26255348)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p7 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13868054 13868054) (.lf 14435035 18028251)) (.spT (.lf 13813739 13813739) (.lf 14392950 17986166))) (.lf 26165079 26165079)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p8 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13760037 13760037) (.lf 14352552 17916226)) (.spT (.lf 13706937 13706937) (.lf 14296706 17846418))) (.lf 23049791 28812563)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p9 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13654430 13654430) (.lf 14254821 17797156)) (.spT (.lf 13602506 13602506) (.lf 14213099 17741527))) (.lf 22959840 28681907)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p10 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13551155 13551155) (.lf 14175173 17678633)) (.spT (.lf 13500368 13500368) (.lf 14133826 17623503))) (.lf 22906732 28624525)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p11 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13450135 13450135) (.lf 14099370 17568451)) (.spT (.lf 13400448 13400448) (.lf 14058184 17513536))) (.lf 22853561 28512897)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p12 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13351298 13351298) (.lf 14010051 17461006)) (.spT (.lf 13302676 13302676) (.lf 13975863 17413144))) (.lf 22764198 28383169)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p13 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13254573 13254573) (.lf 13931296 17354510)) (.spT (.lf 13206982 13206982) (.lf 13890641 17300303))) (.lf 22746980 28397447)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p14 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13159895 13159895) (.lf 13856708 17248936)) (.spT (.lf 13113303 13113303) (.lf 13822960 17194940))) (.lf 22658255 28215052)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_27_p15 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11521278 14343814) (.lf 13782463 17143377)) (.spT (.lf 11487557 14298222) (.lf 13742124 17089592))) (.lf 22569832 28157842)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_27 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14699181 14699181) (.lf 15113319 18954861)) (.spT (.lf 14635060 14635060) (.lf 15061838 18888671))) (.lf 19376032 24321328)) (.spT (.spC (.spT (.lf 14571725 14571725) (.lf 15003146 18810195)) (.spT (.lf 14509160 14509160) (.lf 14959234 18744328))) (.lf 19281699 24189262))) (.spC (.spT (.spC (.spT (.lf 14447352 14447352) (.lf 14900756 18675556)) (.spT (.lf 14386287 14386287) (.lf 14857059 18610010))) (.lf 19187550 24057489)) (.spT (.spC (.spT (.lf 14325952 14325952) (.lf 14811385 18542060)) (.spT (.lf 14266334 14266334) (.lf 14753697 18469950))) (.lf 26541259 26541259)))) (.spC (.spC (.spT (.spC (.spT (.lf 14207420 14207420) (.lf 14711097 18411340)) (.spT (.lf 14149199 14149199) (.lf 14667998 18346691))) (.lf 26443347 26443347)) (.spT (.spC (.spT (.lf 14091656 14091656) (.lf 14618900 18285743)) (.spT (.lf 14034782 14034782) (.lf 14562292 18214984))) (.lf 26348074 26348074))) (.spC (.spT (.spC (.spT (.lf 13978565 13978565) (.lf 14519698 18159369)) (.spT (.lf 13922992 13922992) (.lf 14477449 18088954))) (.lf 26255348 26255348)) (.spT (.spC (.spT (.lf 13868054 13868054) (.lf 14435035 18028251)) (.spT (.lf 13813739 13813739) (.lf 14392950 17986166))) (.lf 26165079 26165079))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13760037 13760037) (.lf 14352552 17916226)) (.spT (.lf 13706937 13706937) (.lf 14296706 17846418))) (.lf 23049791 28812563)) (.spT (.spC (.spT (.lf 13654430 13654430) (.lf 14254821 17797156)) (.spT (.lf 13602506 13602506) (.lf 14213099 17741527))) (.lf 22959840 28681907))) (.spC (.spT (.spC (.spT (.lf 13551155 13551155) (.lf 14175173 17678633)) (.spT (.lf 13500368 13500368) (.lf 14133826 17623503))) (.lf 22906732 28624525)) (.spT (.spC (.spT (.lf 13450135 13450135) (.lf 14099370 17568451)) (.spT (.lf 13400448 13400448) (.lf 14058184 17513536))) (.lf 22853561 28512897)))) (.spC (.spC (.spT (.spC (.spT (.lf 13351298 13351298) (.lf 14010051 17461006)) (.spT (.lf 13302676 13302676) (.lf 13975863 17413144))) (.lf 22764198 28383169)) (.spT (.spC (.spT (.lf 13254573 13254573) (.lf 13931296 17354510)) (.spT (.lf 13206982 13206982) (.lf 13890641 17300303))) (.lf 22746980 28397447))) (.spC (.spT (.spC (.spT (.lf 13159895 13159895) (.lf 13856708 17248936)) (.spT (.lf 13113303 13113303) (.lf 13822960 17194940))) (.lf 22658255 28215052)) (.spT (.spC (.spT (.lf 11521278 14343814) (.lf 13782463 17143377)) (.spT (.lf 11487557 14298222) (.lf 13742124 17089592))) (.lf 22569832 28157842)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩) (by decide +kernel) c4_B3_sub_27_p0 c4_B3_sub_27_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩) (by decide +kernel) c4_B3_sub_27_p2 c4_B3_sub_27_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩) (by decide +kernel) c4_B3_sub_27_p4 c4_B3_sub_27_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩) (by decide +kernel) c4_B3_sub_27_p6 c4_B3_sub_27_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩) (by decide +kernel) c4_B3_sub_27_p8 c4_B3_sub_27_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩) (by decide +kernel) c4_B3_sub_27_p10 c4_B3_sub_27_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩) (by decide +kernel) c4_B3_sub_27_p12 c4_B3_sub_27_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩) (by decide +kernel) c4_B3_sub_27_p14 c4_B3_sub_27_p15))))

private theorem c4_B3_sub_28_p0 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11459568 14258178) (.lf 13708642 17042746)) (.spT (.lf 11426126 14219631) (.lf 13668637 16996073))) (.lf 22534785 28060189)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p1 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11403788 14176150) (.lf 13641914 16947163)) (.spT (.lf 11370476 14137753) (.lf 13602064 16900672))) (.lf 22482168 28012055)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p2 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11337250 14098728) (.lf 13562318 16853574)) (.spT (.lf 11315107 14051131) (.lf 13535829 16800596))) (.lf 22416473 27916670)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p3 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11282022 14017412) (.lf 13496250 16758838)) (.spT (.lf 11254451 13977937) (.lf 13463268 16712663))) (.lf 22329080 27798593)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p4 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11225303 13939073) (.lf 13428400 16666717)) (.spT (.lf 11197911 13899854) (.lf 13395632 16620842))) (.lf 22311641 27733153)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p5 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11170628 13861296) (.lf 13362994 16575654)) (.spT (.lf 11039265 13718181) (.lf 13330433 16530069))) (.lf 22257223 27667341)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p6 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11014045 13678303) (.lf 13299979 16483768)) (.spT (.lf 10987208 13646250) (.lf 13267571 16444879))) (.lf 22215843 27604787)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p7 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10953167 13606299) (.lf 13226466 16396257)) (.spT (.lf 10931816 13573064) (.lf 13200683 16357583))) (.lf 22185441 27510643)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p8 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10904968 13541990) (.lf 13168263 16319670)) (.spT (.lf 10883690 13502445) (.lf 13142569 16274705))) (.lf 22109365 27439126)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p9 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10857157 13466859) (.lf 13110530 16232362)) (.spT (.lf 10835931 13427411) (.lf 13084898 16187506))) (.lf 22055466 27356750)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p10 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10810809 13347384) (.lf 13054562 16152075)) (.spT (.lf 10784493 13309722) (.lf 13022784 16107586))) (.lf 21990913 27271835)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p11 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10758207 13283047) (.lf 12991043 16074091)) (.spT (.lf 10737215 13244133) (.lf 12965694 16029731))) (.lf 21994919 27238450)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p12 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10660507 13214518) (.lf 12934075 15993323)) (.spT (.lf 10639686 13175737) (.lf 12908813 15949115))) (.lf 21919854 27151157)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p13 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10614705 13097696) (.lf 12878504 15914869)) (.spT (.lf 10588878 13066949) (.lf 12847170 15877267))) (.lf 21866417 27069574)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p14 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10568227 13033623) (.lf 12822114 15838460)) (.spT (.lf 10547626 13001599) (.lf 12797120 15800969))) (.lf 21802501 27053264)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_28_p15 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10521890 12969731) (.lf 12765895 15762271)) (.spT (.lf 10496215 12939164) (.lf 12734744 15724889))) (.lf 21806200 26969172)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_28 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11459568 14258178) (.lf 13708642 17042746)) (.spT (.lf 11426126 14219631) (.lf 13668637 16996073))) (.lf 22534785 28060189)) (.spT (.spC (.spT (.lf 11403788 14176150) (.lf 13641914 16947163)) (.spT (.lf 11370476 14137753) (.lf 13602064 16900672))) (.lf 22482168 28012055))) (.spC (.spT (.spC (.spT (.lf 11337250 14098728) (.lf 13562318 16853574)) (.spT (.lf 11315107 14051131) (.lf 13535829 16800596))) (.lf 22416473 27916670)) (.spT (.spC (.spT (.lf 11282022 14017412) (.lf 13496250 16758838)) (.spT (.lf 11254451 13977937) (.lf 13463268 16712663))) (.lf 22329080 27798593)))) (.spC (.spC (.spT (.spC (.spT (.lf 11225303 13939073) (.lf 13428400 16666717)) (.spT (.lf 11197911 13899854) (.lf 13395632 16620842))) (.lf 22311641 27733153)) (.spT (.spC (.spT (.lf 11170628 13861296) (.lf 13362994 16575654)) (.spT (.lf 11039265 13718181) (.lf 13330433 16530069))) (.lf 22257223 27667341))) (.spC (.spT (.spC (.spT (.lf 11014045 13678303) (.lf 13299979 16483768)) (.spT (.lf 10987208 13646250) (.lf 13267571 16444879))) (.lf 22215843 27604787)) (.spT (.spC (.spT (.lf 10953167 13606299) (.lf 13226466 16396257)) (.spT (.lf 10931816 13573064) (.lf 13200683 16357583))) (.lf 22185441 27510643))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10904968 13541990) (.lf 13168263 16319670)) (.spT (.lf 10883690 13502445) (.lf 13142569 16274705))) (.lf 22109365 27439126)) (.spT (.spC (.spT (.lf 10857157 13466859) (.lf 13110530 16232362)) (.spT (.lf 10835931 13427411) (.lf 13084898 16187506))) (.lf 22055466 27356750))) (.spC (.spT (.spC (.spT (.lf 10810809 13347384) (.lf 13054562 16152075)) (.spT (.lf 10784493 13309722) (.lf 13022784 16107586))) (.lf 21990913 27271835)) (.spT (.spC (.spT (.lf 10758207 13283047) (.lf 12991043 16074091)) (.spT (.lf 10737215 13244133) (.lf 12965694 16029731))) (.lf 21994919 27238450)))) (.spC (.spC (.spT (.spC (.spT (.lf 10660507 13214518) (.lf 12934075 15993323)) (.spT (.lf 10639686 13175737) (.lf 12908813 15949115))) (.lf 21919854 27151157)) (.spT (.spC (.spT (.lf 10614705 13097696) (.lf 12878504 15914869)) (.spT (.lf 10588878 13066949) (.lf 12847170 15877267))) (.lf 21866417 27069574))) (.spC (.spT (.spC (.spT (.lf 10568227 13033623) (.lf 12822114 15838460)) (.spT (.lf 10547626 13001599) (.lf 12797120 15800969))) (.lf 21802501 27053264)) (.spT (.spC (.spT (.lf 10521890 12969731) (.lf 12765895 15762271)) (.spT (.lf 10496215 12939164) (.lf 12734744 15724889))) (.lf 21806200 26969172)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) c4_B3_sub_28_p0 c4_B3_sub_28_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) c4_B3_sub_28_p2 c4_B3_sub_28_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) c4_B3_sub_28_p4 c4_B3_sub_28_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) c4_B3_sub_28_p6 c4_B3_sub_28_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) c4_B3_sub_28_p8 c4_B3_sub_28_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) c4_B3_sub_28_p10 c4_B3_sub_28_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) c4_B3_sub_28_p12 c4_B3_sub_28_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) c4_B3_sub_28_p14 c4_B3_sub_28_p15))))

private theorem c4_B3_sub_29_p0 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10427589 12863263) (.lf 12711728 15693609)) (.spT (.lf 10407203 12825306) (.lf 12686876 15650118))) (.lf 21745511 26887959)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_29_p1 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10387596 12806219) (.lf 12662974 15625709)) (.spT (.lf 10367357 12774704) (.lf 12638302 15588701))) (.lf 21736677 26876991)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_29_p2 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10297821 12744110) (.lf 12613600 15552607)) (.spT (.lf 10272717 12707907) (.lf 12582850 15509557))) (.lf 21706534 26801697)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_29_p3 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10301726 12684800) (.lf 12558295 15480983)) (.spT (.lf 10237644 12603104) (.lf 12539890 15444173))) (.lf 21653592 26721041)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_29_p4 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10261673 12584531) (.lf 12509468 15418707)) (.spT (.lf 10241591 12553357) (.lf 12484987 15381987))) (.lf 21601060 26715876)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_29_p5 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10222046 12524190) (.lf 12461161 15347422)) (.spT (.lf 10153539 12499330) (.lf 12436870 15317058))) (.lf 21548374 26635449)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_29_p6 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10133628 12462766) (.lf 12412482 15274969)) (.spT (.spC (.lf 10113951 12444124) (.lf 10113951 12444124)) (.lf 12388380 15250867))) (.lf 21628481 26638111)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_29_p7 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10050805 12368778) (.lf 12370222 15219727)) (.spT (.lf 10026374 12339625) (.lf 12340153 15183645))) (.lf 21586280 26560698)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_29 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10427589 12863263) (.lf 12711728 15693609)) (.spT (.lf 10407203 12825306) (.lf 12686876 15650118))) (.lf 21745511 26887959)) (.spT (.spC (.spT (.lf 10387596 12806219) (.lf 12662974 15625709)) (.spT (.lf 10367357 12774704) (.lf 12638302 15588701))) (.lf 21736677 26876991))) (.spC (.spT (.spC (.spT (.lf 10297821 12744110) (.lf 12613600 15552607)) (.spT (.lf 10272717 12707907) (.lf 12582850 15509557))) (.lf 21706534 26801697)) (.spT (.spC (.spT (.lf 10301726 12684800) (.lf 12558295 15480983)) (.spT (.lf 10237644 12603104) (.lf 12539890 15444173))) (.lf 21653592 26721041)))) (.spC (.spC (.spT (.spC (.spT (.lf 10261673 12584531) (.lf 12509468 15418707)) (.spT (.lf 10241591 12553357) (.lf 12484987 15381987))) (.lf 21601060 26715876)) (.spT (.spC (.spT (.lf 10222046 12524190) (.lf 12461161 15347422)) (.spT (.lf 10153539 12499330) (.lf 12436870 15317058))) (.lf 21548374 26635449))) (.spC (.spT (.spC (.spT (.lf 10133628 12462766) (.lf 12412482 15274969)) (.spT (.spC (.lf 10113951 12444124) (.lf 10113951 12444124)) (.lf 12388380 15250867))) (.lf 21628481 26638111)) (.spT (.spC (.spT (.lf 10050805 12368778) (.lf 12370222 15219727)) (.spT (.lf 10026374 12339625) (.lf 12340153 15183645))) (.lf 21586280 26560698))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) c4_B3_sub_29_p0 c4_B3_sub_29_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) c4_B3_sub_29_p2 c4_B3_sub_29_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) c4_B3_sub_29_p4 c4_B3_sub_29_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) c4_B3_sub_29_p6 c4_B3_sub_29_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14699181 14699181) (.lf 15113319 18954861)) (.spT (.lf 14635060 14635060) (.lf 15061838 18888671))) (.lf 19376032 24321328)) (.spT (.spC (.spT (.lf 14571725 14571725) (.lf 15003146 18810195)) (.spT (.lf 14509160 14509160) (.lf 14959234 18744328))) (.lf 19281699 24189262))) (.spC (.spT (.spC (.spT (.lf 14447352 14447352) (.lf 14900756 18675556)) (.spT (.lf 14386287 14386287) (.lf 14857059 18610010))) (.lf 19187550 24057489)) (.spT (.spC (.spT (.lf 14325952 14325952) (.lf 14811385 18542060)) (.spT (.lf 14266334 14266334) (.lf 14753697 18469950))) (.lf 26541259 26541259)))) (.spC (.spC (.spT (.spC (.spT (.lf 14207420 14207420) (.lf 14711097 18411340)) (.spT (.lf 14149199 14149199) (.lf 14667998 18346691))) (.lf 26443347 26443347)) (.spT (.spC (.spT (.lf 14091656 14091656) (.lf 14618900 18285743)) (.spT (.lf 14034782 14034782) (.lf 14562292 18214984))) (.lf 26348074 26348074))) (.spC (.spT (.spC (.spT (.lf 13978565 13978565) (.lf 14519698 18159369)) (.spT (.lf 13922992 13922992) (.lf 14477449 18088954))) (.lf 26255348 26255348)) (.spT (.spC (.spT (.lf 13868054 13868054) (.lf 14435035 18028251)) (.spT (.lf 13813739 13813739) (.lf 14392950 17986166))) (.lf 26165079 26165079))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13760037 13760037) (.lf 14352552 17916226)) (.spT (.lf 13706937 13706937) (.lf 14296706 17846418))) (.lf 23049791 28812563)) (.spT (.spC (.spT (.lf 13654430 13654430) (.lf 14254821 17797156)) (.spT (.lf 13602506 13602506) (.lf 14213099 17741527))) (.lf 22959840 28681907))) (.spC (.spT (.spC (.spT (.lf 13551155 13551155) (.lf 14175173 17678633)) (.spT (.lf 13500368 13500368) (.lf 14133826 17623503))) (.lf 22906732 28624525)) (.spT (.spC (.spT (.lf 13450135 13450135) (.lf 14099370 17568451)) (.spT (.lf 13400448 13400448) (.lf 14058184 17513536))) (.lf 22853561 28512897)))) (.spC (.spC (.spT (.spC (.spT (.lf 13351298 13351298) (.lf 14010051 17461006)) (.spT (.lf 13302676 13302676) (.lf 13975863 17413144))) (.lf 22764198 28383169)) (.spT (.spC (.spT (.lf 13254573 13254573) (.lf 13931296 17354510)) (.spT (.lf 13206982 13206982) (.lf 13890641 17300303))) (.lf 22746980 28397447))) (.spC (.spT (.spC (.spT (.lf 13159895 13159895) (.lf 13856708 17248936)) (.spT (.lf 13113303 13113303) (.lf 13822960 17194940))) (.lf 22658255 28215052)) (.spT (.spC (.spT (.lf 11521278 14343814) (.lf 13782463 17143377)) (.spT (.lf 11487557 14298222) (.lf 13742124 17089592))) (.lf 22569832 28157842)))))) = true) ∧
    (evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11459568 14258178) (.lf 13708642 17042746)) (.spT (.lf 11426126 14219631) (.lf 13668637 16996073))) (.lf 22534785 28060189)) (.spT (.spC (.spT (.lf 11403788 14176150) (.lf 13641914 16947163)) (.spT (.lf 11370476 14137753) (.lf 13602064 16900672))) (.lf 22482168 28012055))) (.spC (.spT (.spC (.spT (.lf 11337250 14098728) (.lf 13562318 16853574)) (.spT (.lf 11315107 14051131) (.lf 13535829 16800596))) (.lf 22416473 27916670)) (.spT (.spC (.spT (.lf 11282022 14017412) (.lf 13496250 16758838)) (.spT (.lf 11254451 13977937) (.lf 13463268 16712663))) (.lf 22329080 27798593)))) (.spC (.spC (.spT (.spC (.spT (.lf 11225303 13939073) (.lf 13428400 16666717)) (.spT (.lf 11197911 13899854) (.lf 13395632 16620842))) (.lf 22311641 27733153)) (.spT (.spC (.spT (.lf 11170628 13861296) (.lf 13362994 16575654)) (.spT (.lf 11039265 13718181) (.lf 13330433 16530069))) (.lf 22257223 27667341))) (.spC (.spT (.spC (.spT (.lf 11014045 13678303) (.lf 13299979 16483768)) (.spT (.lf 10987208 13646250) (.lf 13267571 16444879))) (.lf 22215843 27604787)) (.spT (.spC (.spT (.lf 10953167 13606299) (.lf 13226466 16396257)) (.spT (.lf 10931816 13573064) (.lf 13200683 16357583))) (.lf 22185441 27510643))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10904968 13541990) (.lf 13168263 16319670)) (.spT (.lf 10883690 13502445) (.lf 13142569 16274705))) (.lf 22109365 27439126)) (.spT (.spC (.spT (.lf 10857157 13466859) (.lf 13110530 16232362)) (.spT (.lf 10835931 13427411) (.lf 13084898 16187506))) (.lf 22055466 27356750))) (.spC (.spT (.spC (.spT (.lf 10810809 13347384) (.lf 13054562 16152075)) (.spT (.lf 10784493 13309722) (.lf 13022784 16107586))) (.lf 21990913 27271835)) (.spT (.spC (.spT (.lf 10758207 13283047) (.lf 12991043 16074091)) (.spT (.lf 10737215 13244133) (.lf 12965694 16029731))) (.lf 21994919 27238450)))) (.spC (.spC (.spT (.spC (.spT (.lf 10660507 13214518) (.lf 12934075 15993323)) (.spT (.lf 10639686 13175737) (.lf 12908813 15949115))) (.lf 21919854 27151157)) (.spT (.spC (.spT (.lf 10614705 13097696) (.lf 12878504 15914869)) (.spT (.lf 10588878 13066949) (.lf 12847170 15877267))) (.lf 21866417 27069574))) (.spC (.spT (.spC (.spT (.lf 10568227 13033623) (.lf 12822114 15838460)) (.spT (.lf 10547626 13001599) (.lf 12797120 15800969))) (.lf 21802501 27053264)) (.spT (.spC (.spT (.lf 10521890 12969731) (.lf 12765895 15762271)) (.spT (.lf 10496215 12939164) (.lf 12734744 15724889))) (.lf 21806200 26969172)))))) = true) ∧
    (evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10427589 12863263) (.lf 12711728 15693609)) (.spT (.lf 10407203 12825306) (.lf 12686876 15650118))) (.lf 21745511 26887959)) (.spT (.spC (.spT (.lf 10387596 12806219) (.lf 12662974 15625709)) (.spT (.lf 10367357 12774704) (.lf 12638302 15588701))) (.lf 21736677 26876991))) (.spC (.spT (.spC (.spT (.lf 10297821 12744110) (.lf 12613600 15552607)) (.spT (.lf 10272717 12707907) (.lf 12582850 15509557))) (.lf 21706534 26801697)) (.spT (.spC (.spT (.lf 10301726 12684800) (.lf 12558295 15480983)) (.spT (.lf 10237644 12603104) (.lf 12539890 15444173))) (.lf 21653592 26721041)))) (.spC (.spC (.spT (.spC (.spT (.lf 10261673 12584531) (.lf 12509468 15418707)) (.spT (.lf 10241591 12553357) (.lf 12484987 15381987))) (.lf 21601060 26715876)) (.spT (.spC (.spT (.lf 10222046 12524190) (.lf 12461161 15347422)) (.spT (.lf 10153539 12499330) (.lf 12436870 15317058))) (.lf 21548374 26635449))) (.spC (.spT (.spC (.spT (.lf 10133628 12462766) (.lf 12412482 15274969)) (.spT (.spC (.lf 10113951 12444124) (.lf 10113951 12444124)) (.lf 12388380 15250867))) (.lf 21628481 26638111)) (.spT (.spC (.spT (.lf 10050805 12368778) (.lf 12370222 15219727)) (.spT (.lf 10026374 12339625) (.lf 12340153 15183645))) (.lf 21586280 26560698))))) = true) :=
  ⟨c4_B3_sub_27, c4_B3_sub_28, c4_B3_sub_29⟩
