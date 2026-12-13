-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:47:31.970521+00:00
-- url     : https://prove2.me/submissions/09719849-c380-4f9e-bd4c-7928f3cc2742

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_31_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14099906 14099906) (.lf 15626529 17219927)) (.spT (.lf 14038399 14038399) (.lf 15565726 17159123))) (.lf 24482774 27022409)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13977646 13977646) (.lf 15512689 17096254)) (.spT (.lf 13917632 13917632) (.lf 15452152 17035717))) (.lf 24375551 26893642)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13858344 13858344) (.lf 15405727 16972235)) (.spT (.lf 13799768 13799768) (.lf 15353148 16904633))) (.lf 24256622 26753096)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13741893 13741893) (.lf 15299563 16849017)) (.spT (.lf 13684706 13684706) (.lf 15254827 16789370))) (.lf 24177087 26690540)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13628194 13628194) (.lf 15195346 16738817)) (.spT (.lf 13572346 13572346) (.lf 15143460 16672106))) (.lf 24074160 26546348)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p5 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13517150 13517150) (.lf 15106571 16614523)) (.spT (.lf 13462594 13462594) (.lf 15047504 16555455))) (.lf 23980304 26498374)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p6 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13408668 13408668) (.lf 15000990 16504307)) (.spT (.lf 13355361 13355361) (.lf 14957128 16460445))) (.lf 23939598 26369521)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p7 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13302663 13302663) (.lf 14910126 16396390)) (.spT (.lf 13250562 13250562) (.lf 14852167 16345675))) (.spC (.lf 23921969 26331151) (.lf 23921969 26331151))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p8 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13199050 13199050) (.lf 14809822 16283919)) (.spT (.lf 12516967 13760337) (.lf 14766560 16240658))) (.spC (.lf 23807312 26214325) (.lf 23807312 26214325))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p9 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12480296 13715063) (.lf 14723299 16188117)) (.spT (.lf 12443804 13672068) (.lf 14680248 16137891))) (.spC (.lf 23691292 26077304) (.lf 23691292 26077304))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p10 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12401431 13626887) (.lf 14630260 16084313)) (.spT (.lf 12336590 13555569) (.lf 14587377 16034283))) (.spC (.lf 23599085 26048637) (.lf 23599085 26048637))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p11 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12294515 13488275) (.lf 14537625 15986929)) (.spT (.lf 12230080 13438662) (.lf 14494909 15929974))) (.spC (.lf 23581470 25926644) (.lf 23581470 25926644))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p12 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12194290 13408999) (.lf 14452492 15893021)) (.spT (.lf 12158773 13360107) (.lf 14410397 15836895))) (.spC (.lf 23552167 25895488) (.lf 23483166 25849487))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p13 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12129094 13328094) (.lf 14375223 15798835)) (.spT (.lf 12037709 13223380) (.lf 17443454 17443454))) (.spC (.lf 23437440 25806609) (.spT (.lf 22218365 22218365) (.lf 23403058 25772227)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p14 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12058189 13186167) (.lf 17401921 17401921)) (.spT (.lf 11973119 13150501) (.lf 17360855 17360855))) (.spC (.spT (.lf 22180467 22180467) (.lf 23368680 25717644)) (.spT (.lf 22143026 22143026) (.lf 23334432 25683396)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_31_p15 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11888411 13061198) (.lf 17320248 17320248)) (.spT (.lf 11853616 13013178) (.lf 17280093 17280093))) (.spC (.spT (.lf 22106037 22106037) (.lf 23311778 25636102)) (.spT (.lf 22069492 22069492) (.lf 23277663 25613359)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_31 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14099906 14099906) (.lf 15626529 17219927)) (.spT (.lf 14038399 14038399) (.lf 15565726 17159123))) (.lf 24482774 27022409)) (.spT (.spC (.spT (.lf 13977646 13977646) (.lf 15512689 17096254)) (.spT (.lf 13917632 13917632) (.lf 15452152 17035717))) (.lf 24375551 26893642))) (.spC (.spT (.spC (.spT (.lf 13858344 13858344) (.lf 15405727 16972235)) (.spT (.lf 13799768 13799768) (.lf 15353148 16904633))) (.lf 24256622 26753096)) (.spT (.spC (.spT (.lf 13741893 13741893) (.lf 15299563 16849017)) (.spT (.lf 13684706 13684706) (.lf 15254827 16789370))) (.lf 24177087 26690540)))) (.spC (.spC (.spT (.spC (.spT (.lf 13628194 13628194) (.lf 15195346 16738817)) (.spT (.lf 13572346 13572346) (.lf 15143460 16672106))) (.lf 24074160 26546348)) (.spT (.spC (.spT (.lf 13517150 13517150) (.lf 15106571 16614523)) (.spT (.lf 13462594 13462594) (.lf 15047504 16555455))) (.lf 23980304 26498374))) (.spC (.spT (.spC (.spT (.lf 13408668 13408668) (.lf 15000990 16504307)) (.spT (.lf 13355361 13355361) (.lf 14957128 16460445))) (.lf 23939598 26369521)) (.spT (.spC (.spT (.lf 13302663 13302663) (.lf 14910126 16396390)) (.spT (.lf 13250562 13250562) (.lf 14852167 16345675))) (.spC (.lf 23921969 26331151) (.lf 23921969 26331151)))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13199050 13199050) (.lf 14809822 16283919)) (.spT (.lf 12516967 13760337) (.lf 14766560 16240658))) (.spC (.lf 23807312 26214325) (.lf 23807312 26214325))) (.spT (.spC (.spT (.lf 12480296 13715063) (.lf 14723299 16188117)) (.spT (.lf 12443804 13672068) (.lf 14680248 16137891))) (.spC (.lf 23691292 26077304) (.lf 23691292 26077304)))) (.spC (.spT (.spC (.spT (.lf 12401431 13626887) (.lf 14630260 16084313)) (.spT (.lf 12336590 13555569) (.lf 14587377 16034283))) (.spC (.lf 23599085 26048637) (.lf 23599085 26048637))) (.spT (.spC (.spT (.lf 12294515 13488275) (.lf 14537625 15986929)) (.spT (.lf 12230080 13438662) (.lf 14494909 15929974))) (.spC (.lf 23581470 25926644) (.lf 23581470 25926644))))) (.spC (.spC (.spT (.spC (.spT (.lf 12194290 13408999) (.lf 14452492 15893021)) (.spT (.lf 12158773 13360107) (.lf 14410397 15836895))) (.spC (.lf 23552167 25895488) (.lf 23483166 25849487))) (.spT (.spC (.spT (.lf 12129094 13328094) (.lf 14375223 15798835)) (.spT (.lf 12037709 13223380) (.lf 17443454 17443454))) (.spC (.lf 23437440 25806609) (.spT (.lf 22218365 22218365) (.lf 23403058 25772227))))) (.spC (.spT (.spC (.spT (.lf 12058189 13186167) (.lf 17401921 17401921)) (.spT (.lf 11973119 13150501) (.lf 17360855 17360855))) (.spC (.spT (.lf 22180467 22180467) (.lf 23368680 25717644)) (.spT (.lf 22143026 22143026) (.lf 23334432 25683396)))) (.spT (.spC (.spT (.lf 11888411 13061198) (.lf 17320248 17320248)) (.spT (.lf 11853616 13013178) (.lf 17280093 17280093))) (.spC (.spT (.lf 22106037 22106037) (.lf 23311778 25636102)) (.spT (.lf 22069492 22069492) (.lf 23277663 25613359)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩) (by decide +kernel) c4_B1b_sub_31_p0 c4_B1b_sub_31_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩) (by decide +kernel) c4_B1b_sub_31_p2 c4_B1b_sub_31_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩) (by decide +kernel) c4_B1b_sub_31_p4 c4_B1b_sub_31_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩) (by decide +kernel) c4_B1b_sub_31_p6 c4_B1b_sub_31_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩) (by decide +kernel) c4_B1b_sub_31_p8 c4_B1b_sub_31_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩) (by decide +kernel) c4_B1b_sub_31_p10 c4_B1b_sub_31_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩) (by decide +kernel) c4_B1b_sub_31_p12 c4_B1b_sub_31_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩) (by decide +kernel) c4_B1b_sub_31_p14 c4_B1b_sub_31_p15))))

private theorem c4_B1b_sub_32_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 11817160 12974679) (.lf 17240383 17240383)) (.spT (.spC (.lf 11782506 12940672) (.lf 11782506 12940672)) (.lf 17201112 17201112))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_32_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22033383 22033383) (.lf 23240017 25564135)) (.spT (.lf 21997704 21997704) (.lf 23217366 25530159))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_32_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 11756228 12904511) (.spT (.lf 11151290 11151290) (.lf 11767708 12910251))) (.lf 17162272 17162272)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_32_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11129848 11129848) (.lf 11750501 12886743)) (.spT (.lf 11108513 11108513) (.lf 11727596 12863837))) (.lf 17123857 17123857)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_32_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21962448 21962448) (.lf 23183312 25507992)) (.spT (.lf 21927609 21927609) (.lf 23149451 25462844))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_32_p5 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11087285 11087285) (.lf 11712232 12843984)) (.spT (.lf 11066163 11066163) (.lf 11689390 12821142))) (.lf 17085860 17085860)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_32_p6 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11045146 11045146) (.lf 11672425 12802668)) (.spT (.lf 11024233 11024233) (.lf 11649649 12774199))) (.lf 17048275 17048275)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_32_p7 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21893180 21893180) (.lf 23113590 25422822)) (.spT (.lf 21859154 21859154) (.lf 23090952 25388865))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_32_p8 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11003424 11003424) (.lf 11630596 12754433)) (.spT (.lf 10982717 10982717) (.lf 11619238 12737396))) (.lf 17011096 17011096)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_32_p9 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10962113 10962113) (.lf 11596508 12715225)) (.spT (.lf 10941610 10941610) (.lf 11579513 12698230))) (.lf 16974317 16974317)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_32_p10 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21825527 21825527) (.lf 23063928 25357794)) (.spT (.lf 21792291 21792291) (.lf 23030208 25324075))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_32 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 11817160 12974679) (.lf 17240383 17240383)) (.spT (.spC (.lf 11782506 12940672) (.lf 11782506 12940672)) (.lf 17201112 17201112))) (.spC (.spT (.lf 22033383 22033383) (.lf 23240017 25564135)) (.spT (.lf 21997704 21997704) (.lf 23217366 25530159)))) (.spT (.spC (.spT (.spC (.lf 11756228 12904511) (.spT (.lf 11151290 11151290) (.lf 11767708 12910251))) (.lf 17162272 17162272)) (.spT (.spC (.spT (.lf 11129848 11129848) (.lf 11750501 12886743)) (.spT (.lf 11108513 11108513) (.lf 11727596 12863837))) (.lf 17123857 17123857))) (.spC (.spT (.lf 21962448 21962448) (.lf 23183312 25507992)) (.spT (.lf 21927609 21927609) (.lf 23149451 25462844))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11087285 11087285) (.lf 11712232 12843984)) (.spT (.lf 11066163 11066163) (.lf 11689390 12821142))) (.lf 17085860 17085860)) (.spT (.spC (.spT (.lf 11045146 11045146) (.lf 11672425 12802668)) (.spT (.lf 11024233 11024233) (.lf 11649649 12774199))) (.lf 17048275 17048275))) (.spC (.spT (.lf 21893180 21893180) (.lf 23113590 25422822)) (.spT (.lf 21859154 21859154) (.lf 23090952 25388865)))) (.spT (.spC (.spT (.spC (.spT (.lf 11003424 11003424) (.lf 11630596 12754433)) (.spT (.lf 10982717 10982717) (.lf 11619238 12737396))) (.lf 17011096 17011096)) (.spT (.spC (.spT (.lf 10962113 10962113) (.lf 11596508 12715225)) (.spT (.lf 10941610 10941610) (.lf 11579513 12698230))) (.lf 16974317 16974317))) (.spC (.spT (.lf 21825527 21825527) (.lf 23063928 25357794)) (.spT (.lf 21792291 21792291) (.lf 23030208 25324075)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1b_sub_32_p0 c4_B1b_sub_32_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩) (by decide +kernel) c4_B1b_sub_32_p2 c4_B1b_sub_32_p3) c4_B1b_sub_32_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩) (by decide +kernel) c4_B1b_sub_32_p5 c4_B1b_sub_32_p6) c4_B1b_sub_32_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩) (by decide +kernel) c4_B1b_sub_32_p8 c4_B1b_sub_32_p9) c4_B1b_sub_32_p10)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14099906 14099906) (.lf 15626529 17219927)) (.spT (.lf 14038399 14038399) (.lf 15565726 17159123))) (.lf 24482774 27022409)) (.spT (.spC (.spT (.lf 13977646 13977646) (.lf 15512689 17096254)) (.spT (.lf 13917632 13917632) (.lf 15452152 17035717))) (.lf 24375551 26893642))) (.spC (.spT (.spC (.spT (.lf 13858344 13858344) (.lf 15405727 16972235)) (.spT (.lf 13799768 13799768) (.lf 15353148 16904633))) (.lf 24256622 26753096)) (.spT (.spC (.spT (.lf 13741893 13741893) (.lf 15299563 16849017)) (.spT (.lf 13684706 13684706) (.lf 15254827 16789370))) (.lf 24177087 26690540)))) (.spC (.spC (.spT (.spC (.spT (.lf 13628194 13628194) (.lf 15195346 16738817)) (.spT (.lf 13572346 13572346) (.lf 15143460 16672106))) (.lf 24074160 26546348)) (.spT (.spC (.spT (.lf 13517150 13517150) (.lf 15106571 16614523)) (.spT (.lf 13462594 13462594) (.lf 15047504 16555455))) (.lf 23980304 26498374))) (.spC (.spT (.spC (.spT (.lf 13408668 13408668) (.lf 15000990 16504307)) (.spT (.lf 13355361 13355361) (.lf 14957128 16460445))) (.lf 23939598 26369521)) (.spT (.spC (.spT (.lf 13302663 13302663) (.lf 14910126 16396390)) (.spT (.lf 13250562 13250562) (.lf 14852167 16345675))) (.spC (.lf 23921969 26331151) (.lf 23921969 26331151)))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13199050 13199050) (.lf 14809822 16283919)) (.spT (.lf 12516967 13760337) (.lf 14766560 16240658))) (.spC (.lf 23807312 26214325) (.lf 23807312 26214325))) (.spT (.spC (.spT (.lf 12480296 13715063) (.lf 14723299 16188117)) (.spT (.lf 12443804 13672068) (.lf 14680248 16137891))) (.spC (.lf 23691292 26077304) (.lf 23691292 26077304)))) (.spC (.spT (.spC (.spT (.lf 12401431 13626887) (.lf 14630260 16084313)) (.spT (.lf 12336590 13555569) (.lf 14587377 16034283))) (.spC (.lf 23599085 26048637) (.lf 23599085 26048637))) (.spT (.spC (.spT (.lf 12294515 13488275) (.lf 14537625 15986929)) (.spT (.lf 12230080 13438662) (.lf 14494909 15929974))) (.spC (.lf 23581470 25926644) (.lf 23581470 25926644))))) (.spC (.spC (.spT (.spC (.spT (.lf 12194290 13408999) (.lf 14452492 15893021)) (.spT (.lf 12158773 13360107) (.lf 14410397 15836895))) (.spC (.lf 23552167 25895488) (.lf 23483166 25849487))) (.spT (.spC (.spT (.lf 12129094 13328094) (.lf 14375223 15798835)) (.spT (.lf 12037709 13223380) (.lf 17443454 17443454))) (.spC (.lf 23437440 25806609) (.spT (.lf 22218365 22218365) (.lf 23403058 25772227))))) (.spC (.spT (.spC (.spT (.lf 12058189 13186167) (.lf 17401921 17401921)) (.spT (.lf 11973119 13150501) (.lf 17360855 17360855))) (.spC (.spT (.lf 22180467 22180467) (.lf 23368680 25717644)) (.spT (.lf 22143026 22143026) (.lf 23334432 25683396)))) (.spT (.spC (.spT (.lf 11888411 13061198) (.lf 17320248 17320248)) (.spT (.lf 11853616 13013178) (.lf 17280093 17280093))) (.spC (.spT (.lf 22106037 22106037) (.lf 23311778 25636102)) (.spT (.lf 22069492 22069492) (.lf 23277663 25613359)))))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 11817160 12974679) (.lf 17240383 17240383)) (.spT (.spC (.lf 11782506 12940672) (.lf 11782506 12940672)) (.lf 17201112 17201112))) (.spC (.spT (.lf 22033383 22033383) (.lf 23240017 25564135)) (.spT (.lf 21997704 21997704) (.lf 23217366 25530159)))) (.spT (.spC (.spT (.spC (.lf 11756228 12904511) (.spT (.lf 11151290 11151290) (.lf 11767708 12910251))) (.lf 17162272 17162272)) (.spT (.spC (.spT (.lf 11129848 11129848) (.lf 11750501 12886743)) (.spT (.lf 11108513 11108513) (.lf 11727596 12863837))) (.lf 17123857 17123857))) (.spC (.spT (.lf 21962448 21962448) (.lf 23183312 25507992)) (.spT (.lf 21927609 21927609) (.lf 23149451 25462844))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11087285 11087285) (.lf 11712232 12843984)) (.spT (.lf 11066163 11066163) (.lf 11689390 12821142))) (.lf 17085860 17085860)) (.spT (.spC (.spT (.lf 11045146 11045146) (.lf 11672425 12802668)) (.spT (.lf 11024233 11024233) (.lf 11649649 12774199))) (.lf 17048275 17048275))) (.spC (.spT (.lf 21893180 21893180) (.lf 23113590 25422822)) (.spT (.lf 21859154 21859154) (.lf 23090952 25388865)))) (.spT (.spC (.spT (.spC (.spT (.lf 11003424 11003424) (.lf 11630596 12754433)) (.spT (.lf 10982717 10982717) (.lf 11619238 12737396))) (.lf 17011096 17011096)) (.spT (.spC (.spT (.lf 10962113 10962113) (.lf 11596508 12715225)) (.spT (.lf 10941610 10941610) (.lf 11579513 12698230))) (.lf 16974317 16974317))) (.spC (.spT (.lf 21825527 21825527) (.lf 23063928 25357794)) (.spT (.lf 21792291 21792291) (.lf 23030208 25324075)))))) = true) :=
  ⟨c4_B1b_sub_31, c4_B1b_sub_32⟩
