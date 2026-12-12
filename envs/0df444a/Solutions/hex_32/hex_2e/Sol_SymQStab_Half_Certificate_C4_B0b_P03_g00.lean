-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:21:18.039282+00:00
-- url     : https://prove2.me/submissions/b38e5243-0247-47c2-b43e-6bb24987b7d2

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_53_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 57416512 58925945) (.lf 57416512 58925945)) (.lf 75889205 75889205)) (.spT (.spC (.lf 57175706 58814668) (.lf 57175706 58814668)) (.lf 75756395 75756395))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_53_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 57036348 58643791) (.lf 57036348 58643791)) (.lf 75641325 75641325)) (.spT (.spC (.lf 56925057 58404792) (.lf 56925057 58404792)) (.lf 75542356 75542356))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_53_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 56713567 58193928) (.lf 56713567 58193928)) (.lf 75458034 75458034)) (.spT (.spC (.lf 56502737 58079521) (.lf 56502737 58079521)) (.lf 75387067 75387067))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_53_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 56420064 57997268) (.lf 56420064 57997268)) (.lf 75328306 75328306)) (.spT (.spC (.lf 56364993 57910550) (.lf 56364993 57910550)) (.lf 75280719 75280719))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_53_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 56311100 57601944) (.lf 56311100 57601944)) (.lf 75243386 75243386)) (.spT (.spC (.lf 56256136 57547477) (.lf 56256136 57547477)) (.lf 75215476 75215476))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_53_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 56101480 57488480) (.lf 56101480 57488480)) (.lf 75196243 75196243)) (.spT (.spC (.lf 55946948 57461286) (.lf 55946948 57461286)) (.lf 75185012 75185012))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_53_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 52093388 52093388) (.lf 56001570 57406830)) (.spT (.lf 52056905 52056905) (.lf 55974266 57379525))) (.lf 75181170 75181170)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_53_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 52022279 52022279) (.lf 55946948 57352385)) (.spT (.lf 51989443 51989443) (.lf 55946948 57352385))) (.lf 75184165 75184165)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_53_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51958334 51958334) (.lf 55919656 57293336)) (.spT (.lf 51928892 51928892) (.lf 55892365 57266045))) (.lf 75193492 75193492)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_53_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51901061 51901061) (.lf 55892352 57266209)) (.spT (.lf 51874785 51874785) (.lf 55865074 57238931))) (.lf 75208692 75208692)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_53 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 57416512 58925945) (.lf 57416512 58925945)) (.lf 75889205 75889205)) (.spT (.spC (.lf 57175706 58814668) (.lf 57175706 58814668)) (.lf 75756395 75756395))) (.spC (.spT (.spC (.lf 57036348 58643791) (.lf 57036348 58643791)) (.lf 75641325 75641325)) (.spT (.spC (.lf 56925057 58404792) (.lf 56925057 58404792)) (.lf 75542356 75542356)))) (.spC (.spC (.spT (.spC (.lf 56713567 58193928) (.lf 56713567 58193928)) (.lf 75458034 75458034)) (.spT (.spC (.lf 56502737 58079521) (.lf 56502737 58079521)) (.lf 75387067 75387067))) (.spC (.spT (.spC (.lf 56420064 57997268) (.lf 56420064 57997268)) (.lf 75328306 75328306)) (.spT (.spC (.lf 56364993 57910550) (.lf 56364993 57910550)) (.lf 75280719 75280719))))) (.spC (.spC (.spC (.spT (.spC (.lf 56311100 57601944) (.lf 56311100 57601944)) (.lf 75243386 75243386)) (.spT (.spC (.lf 56256136 57547477) (.lf 56256136 57547477)) (.lf 75215476 75215476))) (.spC (.spT (.spC (.lf 56101480 57488480) (.lf 56101480 57488480)) (.lf 75196243 75196243)) (.spT (.spC (.lf 55946948 57461286) (.lf 55946948 57461286)) (.lf 75185012 75185012)))) (.spC (.spC (.spT (.spC (.spT (.lf 52093388 52093388) (.lf 56001570 57406830)) (.spT (.lf 52056905 52056905) (.lf 55974266 57379525))) (.lf 75181170 75181170)) (.spT (.spC (.spT (.lf 52022279 52022279) (.lf 55946948 57352385)) (.spT (.lf 51989443 51989443) (.lf 55946948 57352385))) (.lf 75184165 75184165))) (.spC (.spT (.spC (.spT (.lf 51958334 51958334) (.lf 55919656 57293336)) (.spT (.lf 51928892 51928892) (.lf 55892365 57266045))) (.lf 75193492 75193492)) (.spT (.spC (.spT (.lf 51901061 51901061) (.lf 55892352 57266209)) (.spT (.lf 51874785 51874785) (.lf 55865074 57238931))) (.lf 75208692 75208692)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B0b_sub_53_p0 c4_B0b_sub_53_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B0b_sub_53_p2 c4_B0b_sub_53_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B0b_sub_53_p4 c4_B0b_sub_53_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) c4_B0b_sub_53_p6 c4_B0b_sub_53_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) c4_B0b_sub_53_p8 c4_B0b_sub_53_p9))))

private theorem c4_B0b_sub_54_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51850012 51850012) (.lf 55847490 57221715)) (.spT (.lf 51826691 51826691) (.lf 55820274 57194499))) (.lf 75229346 75229346)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51804775 51804775) (.lf 55811037 57167159)) (.spT (.lf 51784217 51784217) (.lf 55811037 57167159))) (.lf 75255070 75255070)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51764973 51764973) (.lf 55793071 57144495)) (.spT (.lf 51747001 51747001) (.lf 55793071 57144495))) (.lf 75285515 75285515)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51730260 51730260) (.lf 55801817 57144371)) (.spT (.lf 51714711 51714711) (.lf 55774650 57117204))) (.lf 75320358 75320358)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51700317 51700317) (.lf 55774676 57117199)) (.spT (.lf 51687040 51687040) (.lf 55747509 57090032))) (.lf 75359305 75359305)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51674848 51674848) (.lf 55747549 57089895)) (.spT (.lf 51663706 51663706) (.lf 55747549 57089895))) (.lf 75402081 75402081)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51653583 51653583) (.lf 55747588 57085178)) (.spT (.lf 51644448 51644448) (.lf 55747588 57085178))) (.lf 75448439 75448439)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51636270 51636270) (.lf 55774809 57085027)) (.spT (.lf 51629023 51629023) (.lf 55774809 57085027))) (.lf 75498145 75498145)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51622678 51622678) (.lf 55774703 57084922)) (.spT (.lf 51617208 51617208) (.lf 55747495 57057715))) (.lf 75550986 75550986)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51612589 51612589) (.lf 55747509 57057551)) (.spT (.lf 51608796 51608796) (.lf 55747509 57057551))) (.lf 75606765 75606765)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p10 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51605804 51605804) (.lf 55774729 57084594)) (.spT (.lf 51603593 51603593) (.lf 55774729 57084594))) (.lf 75665299 75665299)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p11 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51602138 51602138) (.lf 55774703 57052361)) (.spT (.lf 51601419 51601419) (.lf 55774703 57106882))) (.lf 75726418 75726418)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p12 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51601416 51601416) (.lf 55801950 57097068)) (.spT (.lf 51602109 51602109) (.lf 55801950 57097068))) (.lf 75789964 75789964)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p13 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51603478 51603478) (.lf 55829210 57124159)) (.spT (.lf 51605506 51605506) (.lf 55829210 57124159))) (.lf 75855792 75855792)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p14 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51608174 51608174) (.lf 55837896 57123589)) (.spT (.lf 51611464 51611464) (.lf 55837896 57123589))) (.lf 75923763 75923763)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_54_p15 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51615362 51615362) (.lf 55856364 57150805)) (.spT (.lf 51619849 51619849) (.lf 55856364 57150805))) (.lf 75993753 75993753)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_54 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 51850012 51850012) (.lf 55847490 57221715)) (.spT (.lf 51826691 51826691) (.lf 55820274 57194499))) (.lf 75229346 75229346)) (.spT (.spC (.spT (.lf 51804775 51804775) (.lf 55811037 57167159)) (.spT (.lf 51784217 51784217) (.lf 55811037 57167159))) (.lf 75255070 75255070))) (.spC (.spT (.spC (.spT (.lf 51764973 51764973) (.lf 55793071 57144495)) (.spT (.lf 51747001 51747001) (.lf 55793071 57144495))) (.lf 75285515 75285515)) (.spT (.spC (.spT (.lf 51730260 51730260) (.lf 55801817 57144371)) (.spT (.lf 51714711 51714711) (.lf 55774650 57117204))) (.lf 75320358 75320358)))) (.spC (.spC (.spT (.spC (.spT (.lf 51700317 51700317) (.lf 55774676 57117199)) (.spT (.lf 51687040 51687040) (.lf 55747509 57090032))) (.lf 75359305 75359305)) (.spT (.spC (.spT (.lf 51674848 51674848) (.lf 55747549 57089895)) (.spT (.lf 51663706 51663706) (.lf 55747549 57089895))) (.lf 75402081 75402081))) (.spC (.spT (.spC (.spT (.lf 51653583 51653583) (.lf 55747588 57085178)) (.spT (.lf 51644448 51644448) (.lf 55747588 57085178))) (.lf 75448439 75448439)) (.spT (.spC (.spT (.lf 51636270 51636270) (.lf 55774809 57085027)) (.spT (.lf 51629023 51629023) (.lf 55774809 57085027))) (.lf 75498145 75498145))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 51622678 51622678) (.lf 55774703 57084922)) (.spT (.lf 51617208 51617208) (.lf 55747495 57057715))) (.lf 75550986 75550986)) (.spT (.spC (.spT (.lf 51612589 51612589) (.lf 55747509 57057551)) (.spT (.lf 51608796 51608796) (.lf 55747509 57057551))) (.lf 75606765 75606765))) (.spC (.spT (.spC (.spT (.lf 51605804 51605804) (.lf 55774729 57084594)) (.spT (.lf 51603593 51603593) (.lf 55774729 57084594))) (.lf 75665299 75665299)) (.spT (.spC (.spT (.lf 51602138 51602138) (.lf 55774703 57052361)) (.spT (.lf 51601419 51601419) (.lf 55774703 57106882))) (.lf 75726418 75726418)))) (.spC (.spC (.spT (.spC (.spT (.lf 51601416 51601416) (.lf 55801950 57097068)) (.spT (.lf 51602109 51602109) (.lf 55801950 57097068))) (.lf 75789964 75789964)) (.spT (.spC (.spT (.lf 51603478 51603478) (.lf 55829210 57124159)) (.spT (.lf 51605506 51605506) (.lf 55829210 57124159))) (.lf 75855792 75855792))) (.spC (.spT (.spC (.spT (.lf 51608174 51608174) (.lf 55837896 57123589)) (.spT (.lf 51611464 51611464) (.lf 55837896 57123589))) (.lf 75923763 75923763)) (.spT (.spC (.spT (.lf 51615362 51615362) (.lf 55856364 57150805)) (.spT (.lf 51619849 51619849) (.lf 55856364 57150805))) (.lf 75993753 75993753)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) c4_B0b_sub_54_p0 c4_B0b_sub_54_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) c4_B0b_sub_54_p2 c4_B0b_sub_54_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) c4_B0b_sub_54_p4 c4_B0b_sub_54_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) c4_B0b_sub_54_p6 c4_B0b_sub_54_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) c4_B0b_sub_54_p8 c4_B0b_sub_54_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) c4_B0b_sub_54_p10 c4_B0b_sub_54_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) c4_B0b_sub_54_p12 c4_B0b_sub_54_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) c4_B0b_sub_54_p14 c4_B0b_sub_54_p15))))

private theorem c4_B0b_sub_55_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93629355 93629355) (.lf 100631238 104439573)) (.spT (.lf 93562714 93562714) (.lf 100582029 104390364))) (.lf 138027162 138027162)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93512987 93512987) (.lf 100612875 104331886)) (.spT (.lf 93478559 93478559) (.lf 100612875 104331886))) (.lf 138254031 138254031)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93458002 93458002) (.lf 100662147 104321798)) (.spT (.lf 93450051 93450051) (.lf 100662147 104321798))) (.lf 138531444 138531444)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93453579 93453579) (.lf 100711322 104398965)) (.spT (.lf 93467579 93467579) (.lf 100760497 104448141))) (.lf 138849710 138849710)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93491152 93491152) (.lf 100857915 104485395)) (.spT (.lf 93523491 93523491) (.lf 100857915 104534690))) (.lf 139201202 139201202)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93563867 93563867) (.lf 100956312 104581462)) (.spT (.lf 93611627 93611627) (.lf 101055095 104680245))) (.lf 139579853 139579853)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93666178 93666178) (.lf 101084153 104717668)) (.spT (.lf 93726984 93726984) (.lf 101232081 104816286))) (.lf 139980794 139980794)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93793559 93793559) (.lf 101331181 104863080)) (.spT (.lf 93865460 93865460) (.lf 101430041 104961940))) (.lf 140400082 140400082)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p8 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 93942284 93942284) (.lf 101526505 105095862)) (.spT (.lf 94023663 94023663) (.lf 101625652 105195009))) (.lf 140834498 140834498)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p9 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94109262 94109262) (.lf 101774736 105291626)) (.spT (.lf 94198774 94198774) (.lf 101874125 105440710))) (.lf 141281401 141281401)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p10 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94291915 94291915) (.lf 102023405 105527185)) (.spT (.lf 94388428 94388428) (.lf 102123134 105676780))) (.lf 141738605 141738605)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p11 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94488074 94488074) (.lf 102222718 105751268)) (.spT (.lf 94590635 94590635) (.lf 102422762 105951313))) (.lf 142204295 142204295)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p12 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94695907 94695907) (.lf 102571930 106096898)) (.spT (.lf 94803705 94803705) (.lf 102672294 106197262))) (.lf 142676955 142676955)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p13 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 94913857 94913857) (.lf 102772216 106293899)) (.spT (.lf 95026202 95026202) (.lf 102973533 106394558))) (.lf 143155313 143155313)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p14 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 95140594 95140594) (.lf 103073824 106592385)) (.spT (.lf 95256896 95256896) (.lf 103275731 106693339))) (.lf 143638298 143638298)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_55_p15 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 95374980 95374980) (.lf 103403942 106831439)) (.spT (.lf 95494729 95494729) (.lf 103555191 106982688))) (.lf 144125005 144125005)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_55 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 93629355 93629355) (.lf 100631238 104439573)) (.spT (.lf 93562714 93562714) (.lf 100582029 104390364))) (.lf 138027162 138027162)) (.spT (.spC (.spT (.lf 93512987 93512987) (.lf 100612875 104331886)) (.spT (.lf 93478559 93478559) (.lf 100612875 104331886))) (.lf 138254031 138254031))) (.spC (.spT (.spC (.spT (.lf 93458002 93458002) (.lf 100662147 104321798)) (.spT (.lf 93450051 93450051) (.lf 100662147 104321798))) (.lf 138531444 138531444)) (.spT (.spC (.spT (.lf 93453579 93453579) (.lf 100711322 104398965)) (.spT (.lf 93467579 93467579) (.lf 100760497 104448141))) (.lf 138849710 138849710)))) (.spC (.spC (.spT (.spC (.spT (.lf 93491152 93491152) (.lf 100857915 104485395)) (.spT (.lf 93523491 93523491) (.lf 100857915 104534690))) (.lf 139201202 139201202)) (.spT (.spC (.spT (.lf 93563867 93563867) (.lf 100956312 104581462)) (.spT (.lf 93611627 93611627) (.lf 101055095 104680245))) (.lf 139579853 139579853))) (.spC (.spT (.spC (.spT (.lf 93666178 93666178) (.lf 101084153 104717668)) (.spT (.lf 93726984 93726984) (.lf 101232081 104816286))) (.lf 139980794 139980794)) (.spT (.spC (.spT (.lf 93793559 93793559) (.lf 101331181 104863080)) (.spT (.lf 93865460 93865460) (.lf 101430041 104961940))) (.lf 140400082 140400082))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 93942284 93942284) (.lf 101526505 105095862)) (.spT (.lf 94023663 94023663) (.lf 101625652 105195009))) (.lf 140834498 140834498)) (.spT (.spC (.spT (.lf 94109262 94109262) (.lf 101774736 105291626)) (.spT (.lf 94198774 94198774) (.lf 101874125 105440710))) (.lf 141281401 141281401))) (.spC (.spT (.spC (.spT (.lf 94291915 94291915) (.lf 102023405 105527185)) (.spT (.lf 94388428 94388428) (.lf 102123134 105676780))) (.lf 141738605 141738605)) (.spT (.spC (.spT (.lf 94488074 94488074) (.lf 102222718 105751268)) (.spT (.lf 94590635 94590635) (.lf 102422762 105951313))) (.lf 142204295 142204295)))) (.spC (.spC (.spT (.spC (.spT (.lf 94695907 94695907) (.lf 102571930 106096898)) (.spT (.lf 94803705 94803705) (.lf 102672294 106197262))) (.lf 142676955 142676955)) (.spT (.spC (.spT (.lf 94913857 94913857) (.lf 102772216 106293899)) (.spT (.lf 95026202 95026202) (.lf 102973533 106394558))) (.lf 143155313 143155313))) (.spC (.spT (.spC (.spT (.lf 95140594 95140594) (.lf 103073824 106592385)) (.spT (.lf 95256896 95256896) (.lf 103275731 106693339))) (.lf 143638298 143638298)) (.spT (.spC (.spT (.lf 95374980 95374980) (.lf 103403942 106831439)) (.spT (.lf 95494729 95494729) (.lf 103555191 106982688))) (.lf 144125005 144125005)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B0b_sub_55_p0 c4_B0b_sub_55_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B0b_sub_55_p2 c4_B0b_sub_55_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B0b_sub_55_p4 c4_B0b_sub_55_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B0b_sub_55_p6 c4_B0b_sub_55_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B0b_sub_55_p8 c4_B0b_sub_55_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B0b_sub_55_p10 c4_B0b_sub_55_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B0b_sub_55_p12 c4_B0b_sub_55_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B0b_sub_55_p14 c4_B0b_sub_55_p15))))

private theorem c4_B0b_sub_56_p0 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 173573842 173573842) (.lf 185964839 197105320)) (.spT (.lf 174062092 174062092) (.lf 186602328 197651739))) (.spC (.lf 252692673 272923362) (.lf 252692673 272923362))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_56_p1 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 174594581 174594581) (.lf 187289863 198313710)) (.spT (.lf 175162016 175162016) (.lf 188021464 198953861))) (.spC (.lf 254922314 274982788) (.lf 254922314 274982788))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_56_p2 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 175757145 175757145) (.lf 188667061 199674585)) (.spT (.lf 176374245 176374245) (.lf 189496975 200412286))) (.spC (.lf 257922169 278133880) (.lf 257922169 278133880))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_56_p3 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 177008764 177008764) (.lf 190238972 201148100)) (.spT (.lf 177657051 177657051) (.lf 190983548 201892675))) (.spC (.lf 260325563 280476386) (.lf 260325563 280476386))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_56_p4 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 178316156 178316156) (.lf 191731996 202539741)) (.spT (.lf 178983683 178983683) (.lf 192483150 203384789))) (.spC (.lf 263515866 283601750) (.lf 263515866 283601750))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_56_p5 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 179657676 179657676) (.lf 193423749 204168148)) (.spT (.lf 180336528 180336528) (.lf 194181531 204925929))) (.spC (.lf 265841006 285187628) (.lf 265841006 285187628))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_56_p6 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 181018917 181018917) (.lf 194940863 205653012)) (.spT (.lf 181703751 181703751) (.lf 195704589 206416737))) (.spC (.lf 267926123 288213123) (.lf 267926123 288213123))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_56_p7 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 182390124 182390124) (.lf 196470000 207224467)) (.spT (.lf 183077285 183077285) (.lf 197240471 207994938))) (.spC (.lf 270292497 290513765) (.lf 270292497 290513765))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_56 :
    evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 173573842 173573842) (.lf 185964839 197105320)) (.spT (.lf 174062092 174062092) (.lf 186602328 197651739))) (.spC (.lf 252692673 272923362) (.lf 252692673 272923362))) (.spT (.spC (.spT (.lf 174594581 174594581) (.lf 187289863 198313710)) (.spT (.lf 175162016 175162016) (.lf 188021464 198953861))) (.spC (.lf 254922314 274982788) (.lf 254922314 274982788)))) (.spC (.spT (.spC (.spT (.lf 175757145 175757145) (.lf 188667061 199674585)) (.spT (.lf 176374245 176374245) (.lf 189496975 200412286))) (.spC (.lf 257922169 278133880) (.lf 257922169 278133880))) (.spT (.spC (.spT (.lf 177008764 177008764) (.lf 190238972 201148100)) (.spT (.lf 177657051 177657051) (.lf 190983548 201892675))) (.spC (.lf 260325563 280476386) (.lf 260325563 280476386))))) (.spC (.spC (.spT (.spC (.spT (.lf 178316156 178316156) (.lf 191731996 202539741)) (.spT (.lf 178983683 178983683) (.lf 192483150 203384789))) (.spC (.lf 263515866 283601750) (.lf 263515866 283601750))) (.spT (.spC (.spT (.lf 179657676 179657676) (.lf 193423749 204168148)) (.spT (.lf 180336528 180336528) (.lf 194181531 204925929))) (.spC (.lf 265841006 285187628) (.lf 265841006 285187628)))) (.spC (.spT (.spC (.spT (.lf 181018917 181018917) (.lf 194940863 205653012)) (.spT (.lf 181703751 181703751) (.lf 195704589 206416737))) (.spC (.lf 267926123 288213123) (.lf 267926123 288213123))) (.spT (.spC (.spT (.lf 182390124 182390124) (.lf 196470000 207224467)) (.spT (.lf 183077285 183077285) (.lf 197240471 207994938))) (.spC (.lf 270292497 290513765) (.lf 270292497 290513765)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B0b_sub_56_p0 c4_B0b_sub_56_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B0b_sub_56_p2 c4_B0b_sub_56_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) c4_B0b_sub_56_p4 c4_B0b_sub_56_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B0b_sub_56_p6 c4_B0b_sub_56_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 57416512 58925945) (.lf 57416512 58925945)) (.lf 75889205 75889205)) (.spT (.spC (.lf 57175706 58814668) (.lf 57175706 58814668)) (.lf 75756395 75756395))) (.spC (.spT (.spC (.lf 57036348 58643791) (.lf 57036348 58643791)) (.lf 75641325 75641325)) (.spT (.spC (.lf 56925057 58404792) (.lf 56925057 58404792)) (.lf 75542356 75542356)))) (.spC (.spC (.spT (.spC (.lf 56713567 58193928) (.lf 56713567 58193928)) (.lf 75458034 75458034)) (.spT (.spC (.lf 56502737 58079521) (.lf 56502737 58079521)) (.lf 75387067 75387067))) (.spC (.spT (.spC (.lf 56420064 57997268) (.lf 56420064 57997268)) (.lf 75328306 75328306)) (.spT (.spC (.lf 56364993 57910550) (.lf 56364993 57910550)) (.lf 75280719 75280719))))) (.spC (.spC (.spC (.spT (.spC (.lf 56311100 57601944) (.lf 56311100 57601944)) (.lf 75243386 75243386)) (.spT (.spC (.lf 56256136 57547477) (.lf 56256136 57547477)) (.lf 75215476 75215476))) (.spC (.spT (.spC (.lf 56101480 57488480) (.lf 56101480 57488480)) (.lf 75196243 75196243)) (.spT (.spC (.lf 55946948 57461286) (.lf 55946948 57461286)) (.lf 75185012 75185012)))) (.spC (.spC (.spT (.spC (.spT (.lf 52093388 52093388) (.lf 56001570 57406830)) (.spT (.lf 52056905 52056905) (.lf 55974266 57379525))) (.lf 75181170 75181170)) (.spT (.spC (.spT (.lf 52022279 52022279) (.lf 55946948 57352385)) (.spT (.lf 51989443 51989443) (.lf 55946948 57352385))) (.lf 75184165 75184165))) (.spC (.spT (.spC (.spT (.lf 51958334 51958334) (.lf 55919656 57293336)) (.spT (.lf 51928892 51928892) (.lf 55892365 57266045))) (.lf 75193492 75193492)) (.spT (.spC (.spT (.lf 51901061 51901061) (.lf 55892352 57266209)) (.spT (.lf 51874785 51874785) (.lf 55865074 57238931))) (.lf 75208692 75208692)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 51850012 51850012) (.lf 55847490 57221715)) (.spT (.lf 51826691 51826691) (.lf 55820274 57194499))) (.lf 75229346 75229346)) (.spT (.spC (.spT (.lf 51804775 51804775) (.lf 55811037 57167159)) (.spT (.lf 51784217 51784217) (.lf 55811037 57167159))) (.lf 75255070 75255070))) (.spC (.spT (.spC (.spT (.lf 51764973 51764973) (.lf 55793071 57144495)) (.spT (.lf 51747001 51747001) (.lf 55793071 57144495))) (.lf 75285515 75285515)) (.spT (.spC (.spT (.lf 51730260 51730260) (.lf 55801817 57144371)) (.spT (.lf 51714711 51714711) (.lf 55774650 57117204))) (.lf 75320358 75320358)))) (.spC (.spC (.spT (.spC (.spT (.lf 51700317 51700317) (.lf 55774676 57117199)) (.spT (.lf 51687040 51687040) (.lf 55747509 57090032))) (.lf 75359305 75359305)) (.spT (.spC (.spT (.lf 51674848 51674848) (.lf 55747549 57089895)) (.spT (.lf 51663706 51663706) (.lf 55747549 57089895))) (.lf 75402081 75402081))) (.spC (.spT (.spC (.spT (.lf 51653583 51653583) (.lf 55747588 57085178)) (.spT (.lf 51644448 51644448) (.lf 55747588 57085178))) (.lf 75448439 75448439)) (.spT (.spC (.spT (.lf 51636270 51636270) (.lf 55774809 57085027)) (.spT (.lf 51629023 51629023) (.lf 55774809 57085027))) (.lf 75498145 75498145))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 51622678 51622678) (.lf 55774703 57084922)) (.spT (.lf 51617208 51617208) (.lf 55747495 57057715))) (.lf 75550986 75550986)) (.spT (.spC (.spT (.lf 51612589 51612589) (.lf 55747509 57057551)) (.spT (.lf 51608796 51608796) (.lf 55747509 57057551))) (.lf 75606765 75606765))) (.spC (.spT (.spC (.spT (.lf 51605804 51605804) (.lf 55774729 57084594)) (.spT (.lf 51603593 51603593) (.lf 55774729 57084594))) (.lf 75665299 75665299)) (.spT (.spC (.spT (.lf 51602138 51602138) (.lf 55774703 57052361)) (.spT (.lf 51601419 51601419) (.lf 55774703 57106882))) (.lf 75726418 75726418)))) (.spC (.spC (.spT (.spC (.spT (.lf 51601416 51601416) (.lf 55801950 57097068)) (.spT (.lf 51602109 51602109) (.lf 55801950 57097068))) (.lf 75789964 75789964)) (.spT (.spC (.spT (.lf 51603478 51603478) (.lf 55829210 57124159)) (.spT (.lf 51605506 51605506) (.lf 55829210 57124159))) (.lf 75855792 75855792))) (.spC (.spT (.spC (.spT (.lf 51608174 51608174) (.lf 55837896 57123589)) (.spT (.lf 51611464 51611464) (.lf 55837896 57123589))) (.lf 75923763 75923763)) (.spT (.spC (.spT (.lf 51615362 51615362) (.lf 55856364 57150805)) (.spT (.lf 51619849 51619849) (.lf 55856364 57150805))) (.lf 75993753 75993753)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 93629355 93629355) (.lf 100631238 104439573)) (.spT (.lf 93562714 93562714) (.lf 100582029 104390364))) (.lf 138027162 138027162)) (.spT (.spC (.spT (.lf 93512987 93512987) (.lf 100612875 104331886)) (.spT (.lf 93478559 93478559) (.lf 100612875 104331886))) (.lf 138254031 138254031))) (.spC (.spT (.spC (.spT (.lf 93458002 93458002) (.lf 100662147 104321798)) (.spT (.lf 93450051 93450051) (.lf 100662147 104321798))) (.lf 138531444 138531444)) (.spT (.spC (.spT (.lf 93453579 93453579) (.lf 100711322 104398965)) (.spT (.lf 93467579 93467579) (.lf 100760497 104448141))) (.lf 138849710 138849710)))) (.spC (.spC (.spT (.spC (.spT (.lf 93491152 93491152) (.lf 100857915 104485395)) (.spT (.lf 93523491 93523491) (.lf 100857915 104534690))) (.lf 139201202 139201202)) (.spT (.spC (.spT (.lf 93563867 93563867) (.lf 100956312 104581462)) (.spT (.lf 93611627 93611627) (.lf 101055095 104680245))) (.lf 139579853 139579853))) (.spC (.spT (.spC (.spT (.lf 93666178 93666178) (.lf 101084153 104717668)) (.spT (.lf 93726984 93726984) (.lf 101232081 104816286))) (.lf 139980794 139980794)) (.spT (.spC (.spT (.lf 93793559 93793559) (.lf 101331181 104863080)) (.spT (.lf 93865460 93865460) (.lf 101430041 104961940))) (.lf 140400082 140400082))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 93942284 93942284) (.lf 101526505 105095862)) (.spT (.lf 94023663 94023663) (.lf 101625652 105195009))) (.lf 140834498 140834498)) (.spT (.spC (.spT (.lf 94109262 94109262) (.lf 101774736 105291626)) (.spT (.lf 94198774 94198774) (.lf 101874125 105440710))) (.lf 141281401 141281401))) (.spC (.spT (.spC (.spT (.lf 94291915 94291915) (.lf 102023405 105527185)) (.spT (.lf 94388428 94388428) (.lf 102123134 105676780))) (.lf 141738605 141738605)) (.spT (.spC (.spT (.lf 94488074 94488074) (.lf 102222718 105751268)) (.spT (.lf 94590635 94590635) (.lf 102422762 105951313))) (.lf 142204295 142204295)))) (.spC (.spC (.spT (.spC (.spT (.lf 94695907 94695907) (.lf 102571930 106096898)) (.spT (.lf 94803705 94803705) (.lf 102672294 106197262))) (.lf 142676955 142676955)) (.spT (.spC (.spT (.lf 94913857 94913857) (.lf 102772216 106293899)) (.spT (.lf 95026202 95026202) (.lf 102973533 106394558))) (.lf 143155313 143155313))) (.spC (.spT (.spC (.spT (.lf 95140594 95140594) (.lf 103073824 106592385)) (.spT (.lf 95256896 95256896) (.lf 103275731 106693339))) (.lf 143638298 143638298)) (.spT (.spC (.spT (.lf 95374980 95374980) (.lf 103403942 106831439)) (.spT (.lf 95494729 95494729) (.lf 103555191 106982688))) (.lf 144125005 144125005)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 173573842 173573842) (.lf 185964839 197105320)) (.spT (.lf 174062092 174062092) (.lf 186602328 197651739))) (.spC (.lf 252692673 272923362) (.lf 252692673 272923362))) (.spT (.spC (.spT (.lf 174594581 174594581) (.lf 187289863 198313710)) (.spT (.lf 175162016 175162016) (.lf 188021464 198953861))) (.spC (.lf 254922314 274982788) (.lf 254922314 274982788)))) (.spC (.spT (.spC (.spT (.lf 175757145 175757145) (.lf 188667061 199674585)) (.spT (.lf 176374245 176374245) (.lf 189496975 200412286))) (.spC (.lf 257922169 278133880) (.lf 257922169 278133880))) (.spT (.spC (.spT (.lf 177008764 177008764) (.lf 190238972 201148100)) (.spT (.lf 177657051 177657051) (.lf 190983548 201892675))) (.spC (.lf 260325563 280476386) (.lf 260325563 280476386))))) (.spC (.spC (.spT (.spC (.spT (.lf 178316156 178316156) (.lf 191731996 202539741)) (.spT (.lf 178983683 178983683) (.lf 192483150 203384789))) (.spC (.lf 263515866 283601750) (.lf 263515866 283601750))) (.spT (.spC (.spT (.lf 179657676 179657676) (.lf 193423749 204168148)) (.spT (.lf 180336528 180336528) (.lf 194181531 204925929))) (.spC (.lf 265841006 285187628) (.lf 265841006 285187628)))) (.spC (.spT (.spC (.spT (.lf 181018917 181018917) (.lf 194940863 205653012)) (.spT (.lf 181703751 181703751) (.lf 195704589 206416737))) (.spC (.lf 267926123 288213123) (.lf 267926123 288213123))) (.spT (.spC (.spT (.lf 182390124 182390124) (.lf 196470000 207224467)) (.spT (.lf 183077285 183077285) (.lf 197240471 207994938))) (.spC (.lf 270292497 290513765) (.lf 270292497 290513765)))))) = true) :=
  ⟨c4_B0b_sub_53, c4_B0b_sub_54, c4_B0b_sub_55, c4_B0b_sub_56⟩
