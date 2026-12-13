-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P04_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:20:26.592357+00:00
-- url     : https://prove2.me/submissions/f55e4320-4716-4c7e-891b-1279686d7d1e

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

private theorem c4_B2b_sub_89_p0 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 109305861 125530480) (.lf 128359176 147592214)) (.spT (.lf 109145901 125061852) (.lf 128171334 147091300))) (.spC (.spT (.lf 109039366 124582929) (.lf 128046227 146590875)) (.spT (.lf 108986150 124156226) (.lf 127983735 146153430)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_89_p1 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 108879822 123802794) (.lf 127858873 145778538)) (.spT (.lf 108879822 123428208) (.lf 127858873 145403952))) (.spC (.spT (.lf 108932934 123167825) (.lf 127921243 145154288)) (.spT (.lf 108986150 122969608) (.lf 159009525 159009525)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_89_p2 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 109037653 122772343) (.lf 159007773 159007773)) (.spT (.lf 108643526 122563185) (.lf 159047368 159047368))) (.spC (.spT (.lf 108802723 122468322) (.lf 159125760 159125760)) (.spT (.lf 108962180 122373285) (.lf 159240638 159240638)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_89_p3 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 109121457 122277824) (.lf 159389908 159389908)) (.spT (.lf 109838640 122234567) (.lf 159571669 159571669))) (.spC (.spT (.lf 110053196 122254305) (.lf 159784188 159784188)) (.spT (.lf 110322274 122263192) (.lf 160025889 160025889)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_89 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 109305861 125530480) (.lf 128359176 147592214)) (.spT (.lf 109145901 125061852) (.lf 128171334 147091300))) (.spC (.spT (.lf 109039366 124582929) (.lf 128046227 146590875)) (.spT (.lf 108986150 124156226) (.lf 127983735 146153430)))) (.spC (.spC (.spT (.lf 108879822 123802794) (.lf 127858873 145778538)) (.spT (.lf 108879822 123428208) (.lf 127858873 145403952))) (.spC (.spT (.lf 108932934 123167825) (.lf 127921243 145154288)) (.spT (.lf 108986150 122969608) (.lf 159009525 159009525))))) (.spC (.spC (.spC (.spT (.lf 109037653 122772343) (.lf 159007773 159007773)) (.spT (.lf 108643526 122563185) (.lf 159047368 159047368))) (.spC (.spT (.lf 108802723 122468322) (.lf 159125760 159125760)) (.spT (.lf 108962180 122373285) (.lf 159240638 159240638)))) (.spC (.spC (.spT (.lf 109121457 122277824) (.lf 159389908 159389908)) (.spT (.lf 109838640 122234567) (.lf 159571669 159571669))) (.spC (.spT (.lf 110053196 122254305) (.lf 159784188 159784188)) (.spT (.lf 110322274 122263192) (.lf 160025889 160025889)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B2b_sub_89_p0 c4_B2b_sub_89_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B2b_sub_89_p2 c4_B2b_sub_89_p3))

private theorem c4_B2b_sub_90_p0 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 203802390 236270354) (.lf 203802390 236270354)) (.lf 306075965 306075965)) (.spT (.spC (.lf 203802390 234858328) (.lf 203802390 234858328)) (.lf 305362536 305362536))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_90_p1 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 203530280 234225397) (.lf 203530280 234225397)) (.lf 305080647 305080647)) (.spT (.spC (.lf 204027666 233409776) (.spT (.lf 200790659 200790659) (.lf 204226912 233310154))) (.lf 305169355 305169355))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_90_p2 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200848224 200848224) (.lf 204520008 233218298)) (.spT (.lf 200956104 200956104) (.lf 204819891 233018376))) (.lf 305579843 305579843)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_90_p3 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 201111209 201111209) (.lf 205119774 232926030)) (.spT (.lf 201310745 201310745) (.lf 205621535 233026382))) (.lf 306272621 306272621)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_90_p4 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 201552177 201552177) (.lf 206121343 233046434)) (.spT (.lf 201833205 201833205) (.lf 206625554 233248118))) (.lf 307215471 307215471)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_90_p5 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 202151736 202151736) (.lf 207231693 233417176)) (.spT (.lf 202505864 202505864) (.lf 207637234 233518561))) (.lf 308381911 308381911)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_90 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 203802390 236270354) (.lf 203802390 236270354)) (.lf 306075965 306075965)) (.spT (.spC (.lf 203802390 234858328) (.lf 203802390 234858328)) (.lf 305362536 305362536))) (.spC (.spT (.spC (.lf 203530280 234225397) (.lf 203530280 234225397)) (.lf 305080647 305080647)) (.spT (.spC (.lf 204027666 233409776) (.spT (.lf 200790659 200790659) (.lf 204226912 233310154))) (.lf 305169355 305169355)))) (.spC (.spC (.spT (.spC (.spT (.lf 200848224 200848224) (.lf 204520008 233218298)) (.spT (.lf 200956104 200956104) (.lf 204819891 233018376))) (.lf 305579843 305579843)) (.spT (.spC (.spT (.lf 201111209 201111209) (.lf 205119774 232926030)) (.spT (.lf 201310745 201310745) (.lf 205621535 233026382))) (.lf 306272621 306272621))) (.spC (.spT (.spC (.spT (.lf 201552177 201552177) (.lf 206121343 233046434)) (.spT (.lf 201833205 201833205) (.lf 206625554 233248118))) (.lf 307215471 307215471)) (.spT (.spC (.spT (.lf 202151736 202151736) (.lf 207231693 233417176)) (.spT (.lf 202505864 202505864) (.lf 207637234 233518561))) (.lf 308381911 308381911))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B2b_sub_90_p0 c4_B2b_sub_90_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B2b_sub_90_p2 c4_B2b_sub_90_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B2b_sub_90_p4 c4_B2b_sub_90_p5)))

private theorem c4_B2b_sub_91_p0 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 351800728 415873993) (.lf 388193907 461365466)) (.spT (.lf 351972674 414143790) (.lf 388383640 458898936))) (.lf 530690486 642300565)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_91_p1 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 352659783 412568933) (.lf 389141830 457411449)) (.spT (.lf 353868113 412225556) (.lf 390475159 456459071))) (.lf 534573544 637248717)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_91_p2 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 355236286 411779768) (.lf 391984867 456184303)) (.spT (.lf 356977640 411369949) (.lf 393906362 455992154))) (.lf 539270975 635303169)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_91_p3 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 358895010 411656379) (.lf 396022080 456518255)) (.spT (.lf 361007192 412169251) (.lf 398352764 457295150))) (.lf 545092350 637182243)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_91 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 351800728 415873993) (.lf 388193907 461365466)) (.spT (.lf 351972674 414143790) (.lf 388383640 458898936))) (.lf 530690486 642300565)) (.spT (.spC (.spT (.lf 352659783 412568933) (.lf 389141830 457411449)) (.spT (.lf 353868113 412225556) (.lf 390475159 456459071))) (.lf 534573544 637248717))) (.spC (.spT (.spC (.spT (.lf 355236286 411779768) (.lf 391984867 456184303)) (.spT (.lf 356977640 411369949) (.lf 393906362 455992154))) (.lf 539270975 635303169)) (.spT (.spC (.spT (.lf 358895010 411656379) (.lf 396022080 456518255)) (.spT (.lf 361007192 412169251) (.lf 398352764 457295150))) (.lf 545092350 637182243)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B2b_sub_91_p0 c4_B2b_sub_91_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B2b_sub_91_p2 c4_B2b_sub_91_p3))

private theorem c4_B2b_sub_92_p0 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 670419360 824199775) (.lf 738182177 916472547)) (.spT (.lf 675020277 818504815) (.lf 743248133 909959175))) (.lf 1004039819 1280961253)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_92_p1 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 681270848 816515156) (.lf 750130482 907351270)) (.spT (.lf 688834158 817900262) (.lf 760092864 908458201))) (.lf 1023804382 1269882341)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_92 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 670419360 824199775) (.lf 738182177 916472547)) (.spT (.lf 675020277 818504815) (.lf 743248133 909959175))) (.lf 1004039819 1280961253)) (.spT (.spC (.spT (.lf 681270848 816515156) (.lf 750130482 907351270)) (.spT (.lf 688834158 817900262) (.lf 760092864 908458201))) (.lf 1023804382 1269882341))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B2b_sub_92_p0 c4_B2b_sub_92_p1)

theorem c4_B2b_sub_93 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1249665291 1648919476) (.lf 1367155190 1835835224)) (.spT (.lf 1276724973 1631563013) (.lf 1396758945 1811613971))) (.spC (.lf 1816349344 2537272936) (.lf 1816349344 2537272936))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2b_sub_95_p0 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 17396165 17396165) (.lf 18850869 20791092)) (.spT (.lf 17373435 17373435) (.lf 18841682 20763532))) (.lf 28873159 31875933)) (.spT (.spT (.lf 17339583 17339583) (.lf 18786590 20660880)) (.lf 28830905 31821230))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p1 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17294897 17294897) (.lf 18777390 20677782)) (.spT (.lf 17250718 17250718) (.lf 18740769 20632005))) (.lf 28774636 31752264)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p2 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17207040 17207040) (.lf 18704259 20589404)) (.spT (.lf 17163854 17163854) (.lf 18667728 20534607))) (.lf 28704556 31646048)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p3 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17121155 17121155) (.lf 18631303 20494787)) (.spT (.lf 17078935 17078935) (.lf 18594878 20440150))) (.lf 28620543 31537282)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p4 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17037188 17037188) (.lf 18567868 20409675)) (.spT (.lf 16995908 16995908) (.lf 18531532 20355171))) (.lf 28551007 31443510)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p5 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16955087 16955087) (.lf 18503030 20312725)) (.spT (.lf 16914719 16914719) (.lf 18475966 20267618))) (.lf 28495271 31352174)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p6 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16874800 16874800) (.lf 18439968 20227878)) (.spT (.lf 16835321 16835321) (.lf 18412969 20182881))) (.lf 28517568 31350136)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p7 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16796278 16796278) (.lf 18368060 20132577)) (.spT (.lf 16757665 16757665) (.lf 18341127 20096667))) (.lf 28539485 31256338)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p8 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16719475 16719475) (.lf 18312359 20057032)) (.spT (.lf 16681704 16681704) (.lf 18276697 20021370))) (.lf 28483832 31177110)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p9 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16644346 16644346) (.lf 18249929 19981905)) (.spT (.lf 16607395 16607395) (.lf 18232142 19937437))) (.lf 28414393 31083768)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p10 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16570847 16570847) (.lf 18196497 19897727)) (.spT (.lf 16534696 16534696) (.lf 18160992 19862222))) (.lf 28358842 31004514)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p11 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16498936 16498936) (.lf 18134415 19820632)) (.spT (.lf 16463564 16463564) (.lf 18107838 19785196))) (.lf 28303507 30925592)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p12 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16428573 16428573) (.lf 18090257 19745826)) (.spT (.lf 16393960 16393960) (.lf 18054890 19710459))) (.spC (.lf 28338928 30937383) (.lf 28338928 30937383))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p13 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16359719 16359719) (.lf 18026173 19677190)) (.spT (.lf 16325846 16325846) (.lf 18008604 19642051))) (.spC (.lf 28297456 30861329) (.lf 28297456 30861329))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p14 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16292337 16292337) (.lf 17982194 19605480)) (.spT (.lf 16259186 16259186) (.lf 17955904 19570427))) (.spC (.lf 28228418 30779860) (.lf 28228418 30779860))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_95_p15 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15338225 16729317) (.lf 17929614 19530820)) (.spT (.lf 15323246 16705789) (.lf 17912105 19504556))) (.spC (.lf 28200851 30729306) (.lf 28200851 30729306))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_95 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17396165 17396165) (.lf 18850869 20791092)) (.spT (.lf 17373435 17373435) (.lf 18841682 20763532))) (.lf 28873159 31875933)) (.spT (.spT (.lf 17339583 17339583) (.lf 18786590 20660880)) (.lf 28830905 31821230))) (.spT (.spC (.spT (.lf 17294897 17294897) (.lf 18777390 20677782)) (.spT (.lf 17250718 17250718) (.lf 18740769 20632005))) (.lf 28774636 31752264))) (.spC (.spT (.spC (.spT (.lf 17207040 17207040) (.lf 18704259 20589404)) (.spT (.lf 17163854 17163854) (.lf 18667728 20534607))) (.lf 28704556 31646048)) (.spT (.spC (.spT (.lf 17121155 17121155) (.lf 18631303 20494787)) (.spT (.lf 17078935 17078935) (.lf 18594878 20440150))) (.lf 28620543 31537282)))) (.spC (.spC (.spT (.spC (.spT (.lf 17037188 17037188) (.lf 18567868 20409675)) (.spT (.lf 16995908 16995908) (.lf 18531532 20355171))) (.lf 28551007 31443510)) (.spT (.spC (.spT (.lf 16955087 16955087) (.lf 18503030 20312725)) (.spT (.lf 16914719 16914719) (.lf 18475966 20267618))) (.lf 28495271 31352174))) (.spC (.spT (.spC (.spT (.lf 16874800 16874800) (.lf 18439968 20227878)) (.spT (.lf 16835321 16835321) (.lf 18412969 20182881))) (.lf 28517568 31350136)) (.spT (.spC (.spT (.lf 16796278 16796278) (.lf 18368060 20132577)) (.spT (.lf 16757665 16757665) (.lf 18341127 20096667))) (.lf 28539485 31256338))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16719475 16719475) (.lf 18312359 20057032)) (.spT (.lf 16681704 16681704) (.lf 18276697 20021370))) (.lf 28483832 31177110)) (.spT (.spC (.spT (.lf 16644346 16644346) (.lf 18249929 19981905)) (.spT (.lf 16607395 16607395) (.lf 18232142 19937437))) (.lf 28414393 31083768))) (.spC (.spT (.spC (.spT (.lf 16570847 16570847) (.lf 18196497 19897727)) (.spT (.lf 16534696 16534696) (.lf 18160992 19862222))) (.lf 28358842 31004514)) (.spT (.spC (.spT (.lf 16498936 16498936) (.lf 18134415 19820632)) (.spT (.lf 16463564 16463564) (.lf 18107838 19785196))) (.lf 28303507 30925592)))) (.spC (.spC (.spT (.spC (.spT (.lf 16428573 16428573) (.lf 18090257 19745826)) (.spT (.lf 16393960 16393960) (.lf 18054890 19710459))) (.spC (.lf 28338928 30937383) (.lf 28338928 30937383))) (.spT (.spC (.spT (.lf 16359719 16359719) (.lf 18026173 19677190)) (.spT (.lf 16325846 16325846) (.lf 18008604 19642051))) (.spC (.lf 28297456 30861329) (.lf 28297456 30861329)))) (.spC (.spT (.spC (.spT (.lf 16292337 16292337) (.lf 17982194 19605480)) (.spT (.lf 16259186 16259186) (.lf 17955904 19570427))) (.spC (.lf 28228418 30779860) (.lf 28228418 30779860))) (.spT (.spC (.spT (.lf 15338225 16729317) (.lf 17929614 19530820)) (.spT (.lf 15323246 16705789) (.lf 17912105 19504556))) (.spC (.lf 28200851 30729306) (.lf 28200851 30729306))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B2b_sub_95_p0 c4_B2b_sub_95_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B2b_sub_95_p2 c4_B2b_sub_95_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B2b_sub_95_p4 c4_B2b_sub_95_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B2b_sub_95_p6 c4_B2b_sub_95_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B2b_sub_95_p8 c4_B2b_sub_95_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B2b_sub_95_p10 c4_B2b_sub_95_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B2b_sub_95_p12 c4_B2b_sub_95_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B2b_sub_95_p14 c4_B2b_sub_95_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 109305861 125530480) (.lf 128359176 147592214)) (.spT (.lf 109145901 125061852) (.lf 128171334 147091300))) (.spC (.spT (.lf 109039366 124582929) (.lf 128046227 146590875)) (.spT (.lf 108986150 124156226) (.lf 127983735 146153430)))) (.spC (.spC (.spT (.lf 108879822 123802794) (.lf 127858873 145778538)) (.spT (.lf 108879822 123428208) (.lf 127858873 145403952))) (.spC (.spT (.lf 108932934 123167825) (.lf 127921243 145154288)) (.spT (.lf 108986150 122969608) (.lf 159009525 159009525))))) (.spC (.spC (.spC (.spT (.lf 109037653 122772343) (.lf 159007773 159007773)) (.spT (.lf 108643526 122563185) (.lf 159047368 159047368))) (.spC (.spT (.lf 108802723 122468322) (.lf 159125760 159125760)) (.spT (.lf 108962180 122373285) (.lf 159240638 159240638)))) (.spC (.spC (.spT (.lf 109121457 122277824) (.lf 159389908 159389908)) (.spT (.lf 109838640 122234567) (.lf 159571669 159571669))) (.spC (.spT (.lf 110053196 122254305) (.lf 159784188 159784188)) (.spT (.lf 110322274 122263192) (.lf 160025889 160025889)))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 203802390 236270354) (.lf 203802390 236270354)) (.lf 306075965 306075965)) (.spT (.spC (.lf 203802390 234858328) (.lf 203802390 234858328)) (.lf 305362536 305362536))) (.spC (.spT (.spC (.lf 203530280 234225397) (.lf 203530280 234225397)) (.lf 305080647 305080647)) (.spT (.spC (.lf 204027666 233409776) (.spT (.lf 200790659 200790659) (.lf 204226912 233310154))) (.lf 305169355 305169355)))) (.spC (.spC (.spT (.spC (.spT (.lf 200848224 200848224) (.lf 204520008 233218298)) (.spT (.lf 200956104 200956104) (.lf 204819891 233018376))) (.lf 305579843 305579843)) (.spT (.spC (.spT (.lf 201111209 201111209) (.lf 205119774 232926030)) (.spT (.lf 201310745 201310745) (.lf 205621535 233026382))) (.lf 306272621 306272621))) (.spC (.spT (.spC (.spT (.lf 201552177 201552177) (.lf 206121343 233046434)) (.spT (.lf 201833205 201833205) (.lf 206625554 233248118))) (.lf 307215471 307215471)) (.spT (.spC (.spT (.lf 202151736 202151736) (.lf 207231693 233417176)) (.spT (.lf 202505864 202505864) (.lf 207637234 233518561))) (.lf 308381911 308381911))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 351800728 415873993) (.lf 388193907 461365466)) (.spT (.lf 351972674 414143790) (.lf 388383640 458898936))) (.lf 530690486 642300565)) (.spT (.spC (.spT (.lf 352659783 412568933) (.lf 389141830 457411449)) (.spT (.lf 353868113 412225556) (.lf 390475159 456459071))) (.lf 534573544 637248717))) (.spC (.spT (.spC (.spT (.lf 355236286 411779768) (.lf 391984867 456184303)) (.spT (.lf 356977640 411369949) (.lf 393906362 455992154))) (.lf 539270975 635303169)) (.spT (.spC (.spT (.lf 358895010 411656379) (.lf 396022080 456518255)) (.spT (.lf 361007192 412169251) (.lf 398352764 457295150))) (.lf 545092350 637182243)))) = true) ∧
    (evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 670419360 824199775) (.lf 738182177 916472547)) (.spT (.lf 675020277 818504815) (.lf 743248133 909959175))) (.lf 1004039819 1280961253)) (.spT (.spC (.spT (.lf 681270848 816515156) (.lf 750130482 907351270)) (.spT (.lf 688834158 817900262) (.lf 760092864 908458201))) (.lf 1023804382 1269882341))) = true) ∧
    (evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1249665291 1648919476) (.lf 1367155190 1835835224)) (.spT (.lf 1276724973 1631563013) (.lf 1396758945 1811613971))) (.spC (.lf 1816349344 2537272936) (.lf 1816349344 2537272936))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17396165 17396165) (.lf 18850869 20791092)) (.spT (.lf 17373435 17373435) (.lf 18841682 20763532))) (.lf 28873159 31875933)) (.spT (.spT (.lf 17339583 17339583) (.lf 18786590 20660880)) (.lf 28830905 31821230))) (.spT (.spC (.spT (.lf 17294897 17294897) (.lf 18777390 20677782)) (.spT (.lf 17250718 17250718) (.lf 18740769 20632005))) (.lf 28774636 31752264))) (.spC (.spT (.spC (.spT (.lf 17207040 17207040) (.lf 18704259 20589404)) (.spT (.lf 17163854 17163854) (.lf 18667728 20534607))) (.lf 28704556 31646048)) (.spT (.spC (.spT (.lf 17121155 17121155) (.lf 18631303 20494787)) (.spT (.lf 17078935 17078935) (.lf 18594878 20440150))) (.lf 28620543 31537282)))) (.spC (.spC (.spT (.spC (.spT (.lf 17037188 17037188) (.lf 18567868 20409675)) (.spT (.lf 16995908 16995908) (.lf 18531532 20355171))) (.lf 28551007 31443510)) (.spT (.spC (.spT (.lf 16955087 16955087) (.lf 18503030 20312725)) (.spT (.lf 16914719 16914719) (.lf 18475966 20267618))) (.lf 28495271 31352174))) (.spC (.spT (.spC (.spT (.lf 16874800 16874800) (.lf 18439968 20227878)) (.spT (.lf 16835321 16835321) (.lf 18412969 20182881))) (.lf 28517568 31350136)) (.spT (.spC (.spT (.lf 16796278 16796278) (.lf 18368060 20132577)) (.spT (.lf 16757665 16757665) (.lf 18341127 20096667))) (.lf 28539485 31256338))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16719475 16719475) (.lf 18312359 20057032)) (.spT (.lf 16681704 16681704) (.lf 18276697 20021370))) (.lf 28483832 31177110)) (.spT (.spC (.spT (.lf 16644346 16644346) (.lf 18249929 19981905)) (.spT (.lf 16607395 16607395) (.lf 18232142 19937437))) (.lf 28414393 31083768))) (.spC (.spT (.spC (.spT (.lf 16570847 16570847) (.lf 18196497 19897727)) (.spT (.lf 16534696 16534696) (.lf 18160992 19862222))) (.lf 28358842 31004514)) (.spT (.spC (.spT (.lf 16498936 16498936) (.lf 18134415 19820632)) (.spT (.lf 16463564 16463564) (.lf 18107838 19785196))) (.lf 28303507 30925592)))) (.spC (.spC (.spT (.spC (.spT (.lf 16428573 16428573) (.lf 18090257 19745826)) (.spT (.lf 16393960 16393960) (.lf 18054890 19710459))) (.spC (.lf 28338928 30937383) (.lf 28338928 30937383))) (.spT (.spC (.spT (.lf 16359719 16359719) (.lf 18026173 19677190)) (.spT (.lf 16325846 16325846) (.lf 18008604 19642051))) (.spC (.lf 28297456 30861329) (.lf 28297456 30861329)))) (.spC (.spT (.spC (.spT (.lf 16292337 16292337) (.lf 17982194 19605480)) (.spT (.lf 16259186 16259186) (.lf 17955904 19570427))) (.spC (.lf 28228418 30779860) (.lf 28228418 30779860))) (.spT (.spC (.spT (.lf 15338225 16729317) (.lf 17929614 19530820)) (.spT (.lf 15323246 16705789) (.lf 17912105 19504556))) (.spC (.lf 28200851 30729306) (.lf 28200851 30729306))))))) = true) :=
  ⟨c4_B2b_sub_89, c4_B2b_sub_90, c4_B2b_sub_91, c4_B2b_sub_92, c4_B2b_sub_93, c4_B2b_bot_s1_2, c4_B2b_sub_95⟩
