-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P14_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:11:30.80235+00:00
-- url     : https://prove2.me/submissions/a5de8c92-e835-4843-8233-7825e7b5dcab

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_224_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244881988533372188978189434880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14548033 14548033) (.lf 15814504 15826087)) (.spT (.lf 14546655 14546655) (.lf 15814504 15826087))) (.lf 20908276 20908276)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_224_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244881988533372188978189434880, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14545299 14545299) (.lf 15814501 15818365)) (.spT (.lf 14543965 14543965) (.lf 15806783 15818365))) (.lf 20904377 20904377)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_224_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25997023 25997023) (.lf 28525327 28550838)) (.spT (.lf 25992176 25992176) (.lf 28525327 28550838))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_224_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245036731038282861512551825408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14542653 14542653) (.lf 15806783 15818365)) (.spT (.lf 14541363 14541363) (.lf 15806783 15818365))) (.lf 20900606 20900606)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_224_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245036731038282861512551825408, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14540095 14540095) (.lf 15806779 15818361)) (.spT (.lf 14538850 14538850) (.lf 15806779 15810647))) (.lf 20896962 20896962)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_224_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25987487 25987487) (.lf 28525320 28536902)) (.spT (.lf 25982956 25982956) (.lf 28511399 28536902))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_224_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245191473543193534046914215936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14537626 14537626) (.lf 15806779 15810647)) (.spT (.lf 14536425 14536425) (.lf 15799064 15810647))) (.lf 20893445 20893445)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_224_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245191473543193534046914215936, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14535246 14535246) (.lf 15799064 15810647)) (.spT (.lf 14534089 14534089) (.lf 15799064 15810647))) (.lf 20890056 20890056)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_224_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25978583 25978583) (.lf 28511399 28522981)) (.spT (.lf 25974368 25974368) (.lf 28511399 28522981))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_224_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245346216048104206581276606464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14532953 14532953) (.lf 15799068 15809408)) (.spT (.lf 14531840 14531840) (.lf 15799068 15809408))) (.lf 20886792 20886792)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_224_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245346216048104206581276606464, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14530749 14530749) (.lf 15799064 15802936)) (.spT (.lf 14529680 14529680) (.lf 15799064 15802936))) (.lf 20883656 20883656)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_224_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25970311 25970311) (.lf 28497484 28522981)) (.spT (.lf 25966411 25966411) (.lf 28497484 28509066))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_224 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14548033 14548033) (.lf 15814504 15826087)) (.spT (.lf 14546655 14546655) (.lf 15814504 15826087))) (.lf 20908276 20908276)) (.spT (.spC (.spT (.lf 14545299 14545299) (.lf 15814501 15818365)) (.spT (.lf 14543965 14543965) (.lf 15806783 15818365))) (.lf 20904377 20904377))) (.spC (.spT (.lf 25997023 25997023) (.lf 28525327 28550838)) (.spT (.lf 25992176 25992176) (.lf 28525327 28550838)))) (.spT (.spC (.spT (.spC (.spT (.lf 14542653 14542653) (.lf 15806783 15818365)) (.spT (.lf 14541363 14541363) (.lf 15806783 15818365))) (.lf 20900606 20900606)) (.spT (.spC (.spT (.lf 14540095 14540095) (.lf 15806779 15818361)) (.spT (.lf 14538850 14538850) (.lf 15806779 15810647))) (.lf 20896962 20896962))) (.spC (.spT (.lf 25987487 25987487) (.lf 28525320 28536902)) (.spT (.lf 25982956 25982956) (.lf 28511399 28536902))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14537626 14537626) (.lf 15806779 15810647)) (.spT (.lf 14536425 14536425) (.lf 15799064 15810647))) (.lf 20893445 20893445)) (.spT (.spC (.spT (.lf 14535246 14535246) (.lf 15799064 15810647)) (.spT (.lf 14534089 14534089) (.lf 15799064 15810647))) (.lf 20890056 20890056))) (.spC (.spT (.lf 25978583 25978583) (.lf 28511399 28522981)) (.spT (.lf 25974368 25974368) (.lf 28511399 28522981)))) (.spT (.spC (.spT (.spC (.spT (.lf 14532953 14532953) (.lf 15799068 15809408)) (.spT (.lf 14531840 14531840) (.lf 15799068 15809408))) (.lf 20886792 20886792)) (.spT (.spC (.spT (.lf 14530749 14530749) (.lf 15799064 15802936)) (.spT (.lf 14529680 14529680) (.lf 15799064 15802936))) (.lf 20883656 20883656))) (.spC (.spT (.lf 25970311 25970311) (.lf 28497484 28522981)) (.spT (.lf 25966411 25966411) (.lf 28497484 28509066)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244881988533372188978189434880, 0, true⟩) (by decide +kernel) c4_B0a_sub_224_p0 c4_B0a_sub_224_p1) c4_B0a_sub_224_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245036731038282861512551825408, 0, true⟩) (by decide +kernel) c4_B0a_sub_224_p3 c4_B0a_sub_224_p4) c4_B0a_sub_224_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245191473543193534046914215936, 0, true⟩) (by decide +kernel) c4_B0a_sub_224_p6 c4_B0a_sub_224_p7) c4_B0a_sub_224_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245346216048104206581276606464, 0, true⟩) (by decide +kernel) c4_B0a_sub_224_p9 c4_B0a_sub_224_p10) c4_B0a_sub_224_p11)))

private theorem c4_B0a_sub_225_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245500958553014879115638996992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14528633 14528633) (.lf 15791357 15802940)) (.spT (.lf 14527608 14527608) (.lf 15791357 15802940))) (.lf 20880646 20880646)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_225_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245500958553014879115638996992, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14526604 14526604) (.lf 15791357 15801698)) (.spT (.lf 14525623 14525623) (.lf 15791357 15801698))) (.lf 20877762 20877762)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_225_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25962669 25962669) (.lf 28497484 28509066)) (.spT (.lf 25959083 25959083) (.lf 28497484 28509066))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_225_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245655701057925551650001387520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14524664 14524664) (.lf 15791357 15793988)) (.spT (.lf 14523727 14523727) (.lf 15791357 15793988))) (.lf 20875005 20875005)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_225_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245655701057925551650001387520, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14522811 14522811) (.lf 15791354 15795229)) (.spT (.lf 14521918 14521918) (.lf 15791354 15795229))) (.lf 20872374 20872374)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_225_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25955655 25955655) (.lf 28483576 28495158)) (.spT (.lf 25952383 25952383) (.lf 28483576 28495158))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_225_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245810443562836224184363778048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14521046 14521046) (.lf 15791354 15795229)) (.spT (.lf 14520197 14520197) (.lf 15783647 15787522))) (.lf 20869868 20869868)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_225_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245810443562836224184363778048, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14519369 14519369) (.lf 15783647 15793988)) (.spT (.lf 14518563 14518563) (.lf 15783647 15786281))) (.lf 20867489 20867489)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_225_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25949268 25949268) (.lf 28483569 28495151)) (.spT (.lf 25946310 25946310) (.lf 28483569 28495151))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_225_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423245965186067746896718726168576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14517779 14517779) (.lf 15783647 15786281)) (.spT (.lf 14517017 14517017) (.lf 15783647 15786281))) (.lf 20865236 20865236)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_225_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245965186067746896718726168576, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14516277 14516277) (.lf 15783647 15786281)) (.spT (.lf 14515558 14515558) (.lf 15783647 15786281))) (.lf 20863108 20863108)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_225_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25943508 25943508) (.lf 28469668 28481250)) (.spT (.lf 25940862 25940862) (.lf 28469668 28481250))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_225 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14528633 14528633) (.lf 15791357 15802940)) (.spT (.lf 14527608 14527608) (.lf 15791357 15802940))) (.lf 20880646 20880646)) (.spT (.spC (.spT (.lf 14526604 14526604) (.lf 15791357 15801698)) (.spT (.lf 14525623 14525623) (.lf 15791357 15801698))) (.lf 20877762 20877762))) (.spC (.spT (.lf 25962669 25962669) (.lf 28497484 28509066)) (.spT (.lf 25959083 25959083) (.lf 28497484 28509066)))) (.spT (.spC (.spT (.spC (.spT (.lf 14524664 14524664) (.lf 15791357 15793988)) (.spT (.lf 14523727 14523727) (.lf 15791357 15793988))) (.lf 20875005 20875005)) (.spT (.spC (.spT (.lf 14522811 14522811) (.lf 15791354 15795229)) (.spT (.lf 14521918 14521918) (.lf 15791354 15795229))) (.lf 20872374 20872374))) (.spC (.spT (.lf 25955655 25955655) (.lf 28483576 28495158)) (.spT (.lf 25952383 25952383) (.lf 28483576 28495158))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14521046 14521046) (.lf 15791354 15795229)) (.spT (.lf 14520197 14520197) (.lf 15783647 15787522))) (.lf 20869868 20869868)) (.spT (.spC (.spT (.lf 14519369 14519369) (.lf 15783647 15793988)) (.spT (.lf 14518563 14518563) (.lf 15783647 15786281))) (.lf 20867489 20867489))) (.spC (.spT (.lf 25949268 25949268) (.lf 28483569 28495151)) (.spT (.lf 25946310 25946310) (.lf 28483569 28495151)))) (.spT (.spC (.spT (.spC (.spT (.lf 14517779 14517779) (.lf 15783647 15786281)) (.spT (.lf 14517017 14517017) (.lf 15783647 15786281))) (.lf 20865236 20865236)) (.spT (.spC (.spT (.lf 14516277 14516277) (.lf 15783647 15786281)) (.spT (.lf 14515558 14515558) (.lf 15783647 15786281))) (.lf 20863108 20863108))) (.spC (.spT (.lf 25943508 25943508) (.lf 28469668 28481250)) (.spT (.lf 25940862 25940862) (.lf 28469668 28481250)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245500958553014879115638996992, 0, true⟩) (by decide +kernel) c4_B0a_sub_225_p0 c4_B0a_sub_225_p1) c4_B0a_sub_225_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245655701057925551650001387520, 0, true⟩) (by decide +kernel) c4_B0a_sub_225_p3 c4_B0a_sub_225_p4) c4_B0a_sub_225_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245810443562836224184363778048, 0, true⟩) (by decide +kernel) c4_B0a_sub_225_p6 c4_B0a_sub_225_p7) c4_B0a_sub_225_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245965186067746896718726168576, 0, true⟩) (by decide +kernel) c4_B0a_sub_225_p9 c4_B0a_sub_225_p10) c4_B0a_sub_225_p11)))

private theorem c4_B0a_sub_226_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246119928572657569253088559104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14514862 14514862) (.lf 15783651 15785053)) (.spT (.lf 14514187 14514187) (.lf 15783651 15785053))) (.lf 20861106 20861106)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_226_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246119928572657569253088559104, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14513534 14513534) (.lf 15783651 15785053)) (.spT (.lf 14512903 14512903) (.lf 15775948 15785053))) (.lf 20859229 20859229)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_226_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25938372 25938372) (.lf 28469681 28483740)) (.spT (.lf 25936039 25936039) (.lf 28469681 28483740))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_226_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246274671077568241787450949632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14512294 14512294) (.lf 15775951 15778585)) (.spT (.lf 14511707 14511707) (.lf 15775951 15778585))) (.lf 20857478 20857478)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_226_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246274671077568241787450949632, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14511141 14511141) (.lf 15775951 15778585)) (.spT (.lf 14510597 14510597) (.lf 15775951 15778585))) (.lf 20855852 20855852)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_226_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25933862 25933862) (.lf 28469681 28481258)) (.spT (.lf 25931840 25931840) (.lf 28455787 28467364))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_226_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246429413582478914321813340160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14510075 14510075) (.lf 15775951 15778585)) (.spT (.lf 14509575 14509575) (.lf 15775951 15778585))) (.lf 20854351 20854351)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_226_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246429413582478914321813340160, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14509097 14509097) (.lf 15775951 15778585)) (.spT (.lf 14508640 14508640) (.lf 15775951 15778585))) (.lf 20852976 20852976)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_226_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25929975 25929975) (.lf 28455787 28467364)) (.spT (.lf 25928265 25928265) (.lf 28455787 28467364))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_226_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246584156087389586856175730688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14508205 14508205) (.lf 15775951 15776109)) (.spT (.lf 14507792 14507792) (.lf 15775951 15776109))) (.lf 20851726 20851726)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_226_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246584156087389586856175730688, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14507401 14507401) (.lf 15775951 15776109)) (.spT (.lf 14507031 14507031) (.lf 15775951 15776109))) (.lf 20850601 20850601)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_226_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25926710 25926710) (.lf 28455787 28469839)) (.spT (.lf 25925312 25925312) (.lf 28455787 28455945))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_226 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14514862 14514862) (.lf 15783651 15785053)) (.spT (.lf 14514187 14514187) (.lf 15783651 15785053))) (.lf 20861106 20861106)) (.spT (.spC (.spT (.lf 14513534 14513534) (.lf 15783651 15785053)) (.spT (.lf 14512903 14512903) (.lf 15775948 15785053))) (.lf 20859229 20859229))) (.spC (.spT (.lf 25938372 25938372) (.lf 28469681 28483740)) (.spT (.lf 25936039 25936039) (.lf 28469681 28483740)))) (.spT (.spC (.spT (.spC (.spT (.lf 14512294 14512294) (.lf 15775951 15778585)) (.spT (.lf 14511707 14511707) (.lf 15775951 15778585))) (.lf 20857478 20857478)) (.spT (.spC (.spT (.lf 14511141 14511141) (.lf 15775951 15778585)) (.spT (.lf 14510597 14510597) (.lf 15775951 15778585))) (.lf 20855852 20855852))) (.spC (.spT (.lf 25933862 25933862) (.lf 28469681 28481258)) (.spT (.lf 25931840 25931840) (.lf 28455787 28467364))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14510075 14510075) (.lf 15775951 15778585)) (.spT (.lf 14509575 14509575) (.lf 15775951 15778585))) (.lf 20854351 20854351)) (.spT (.spC (.spT (.lf 14509097 14509097) (.lf 15775951 15778585)) (.spT (.lf 14508640 14508640) (.lf 15775951 15778585))) (.lf 20852976 20852976))) (.spC (.spT (.lf 25929975 25929975) (.lf 28455787 28467364)) (.spT (.lf 25928265 25928265) (.lf 28455787 28467364)))) (.spT (.spC (.spT (.spC (.spT (.lf 14508205 14508205) (.lf 15775951 15776109)) (.spT (.lf 14507792 14507792) (.lf 15775951 15776109))) (.lf 20851726 20851726)) (.spT (.spC (.spT (.lf 14507401 14507401) (.lf 15775951 15776109)) (.spT (.lf 14507031 14507031) (.lf 15775951 15776109))) (.lf 20850601 20850601))) (.spC (.spT (.lf 25926710 25926710) (.lf 28455787 28469839)) (.spT (.lf 25925312 25925312) (.lf 28455787 28455945)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246119928572657569253088559104, 0, true⟩) (by decide +kernel) c4_B0a_sub_226_p0 c4_B0a_sub_226_p1) c4_B0a_sub_226_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246274671077568241787450949632, 0, true⟩) (by decide +kernel) c4_B0a_sub_226_p3 c4_B0a_sub_226_p4) c4_B0a_sub_226_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246429413582478914321813340160, 0, true⟩) (by decide +kernel) c4_B0a_sub_226_p6 c4_B0a_sub_226_p7) c4_B0a_sub_226_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246584156087389586856175730688, 0, true⟩) (by decide +kernel) c4_B0a_sub_226_p9 c4_B0a_sub_226_p10) c4_B0a_sub_226_p11)))

private theorem c4_B0a_sub_227_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246738898592300259390538121216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14506684 14506684) (.lf 15775948 15777349)) (.spT (.lf 14506358 14506358) (.lf 15775948 15777349))) (.lf 20849602 20849602)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_227_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246738898592300259390538121216, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14506053 14506053) (.lf 15775948 15776105)) (.spT (.lf 14505771 14505771) (.lf 15775948 15776105))) (.lf 20848727 20848727)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_227_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25924069 25924069) (.lf 28455787 28455945)) (.spT (.lf 25922981 25922981) (.lf 28455787 28455945))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_227_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246893641097210931924900511744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14505510 14505510) (.lf 15775948 15776105)) (.spT (.lf 14505271 14505271) (.lf 15775948 15776105))) (.lf 20847977 20847977)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_227_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246893641097210931924900511744, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14505054 14505054) (.lf 15775948 15776105)) (.spT (.lf 14504858 14504858) (.lf 15775948 15776105))) (.lf 20847353 20847353)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_227_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25922049 25922049) (.lf 28455787 28455945)) (.spT (.lf 25921272 25921272) (.lf 28455787 28455945))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_227_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247048383602121604459262902272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14504684 14504684) (.lf 15775948 15776105)) (.spT (.lf 14504532 14504532) (.lf 15768248 15768406))) (.lf 20846853 20846853)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_227_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423247048383602121604459262902272, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14504402 14504402) (.lf 15768248 15768406)) (.spT (.lf 14504293 14504293) (.lf 15768248 15768406))) (.lf 20846478 20846478)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_227_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25920651 25920651) (.lf 28455787 28455945)) (.spT (.lf 25920185 25920185) (.lf 28455787 28455945))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_227_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247203126107032276993625292800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14504206 14504206) (.lf 15768248 15768406)) (.spT (.lf 14504141 14504141) (.lf 15768248 15768406))) (.lf 20846228 20846228)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_227_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423247203126107032276993625292800, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14504097 14504097) (.lf 15768248 15768406)) (.spT (.lf 14504076 14504076) (.lf 15768248 15768406))) (.lf 20846103 20846103)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_227_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25919874 25919874) (.lf 28455787 28455945)) (.spT (.lf 25919719 25919719) (.lf 28455787 28455945))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_227 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14506684 14506684) (.lf 15775948 15777349)) (.spT (.lf 14506358 14506358) (.lf 15775948 15777349))) (.lf 20849602 20849602)) (.spT (.spC (.spT (.lf 14506053 14506053) (.lf 15775948 15776105)) (.spT (.lf 14505771 14505771) (.lf 15775948 15776105))) (.lf 20848727 20848727))) (.spC (.spT (.lf 25924069 25924069) (.lf 28455787 28455945)) (.spT (.lf 25922981 25922981) (.lf 28455787 28455945)))) (.spT (.spC (.spT (.spC (.spT (.lf 14505510 14505510) (.lf 15775948 15776105)) (.spT (.lf 14505271 14505271) (.lf 15775948 15776105))) (.lf 20847977 20847977)) (.spT (.spC (.spT (.lf 14505054 14505054) (.lf 15775948 15776105)) (.spT (.lf 14504858 14504858) (.lf 15775948 15776105))) (.lf 20847353 20847353))) (.spC (.spT (.lf 25922049 25922049) (.lf 28455787 28455945)) (.spT (.lf 25921272 25921272) (.lf 28455787 28455945))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14504684 14504684) (.lf 15775948 15776105)) (.spT (.lf 14504532 14504532) (.lf 15768248 15768406))) (.lf 20846853 20846853)) (.spT (.spC (.spT (.lf 14504402 14504402) (.lf 15768248 15768406)) (.spT (.lf 14504293 14504293) (.lf 15768248 15768406))) (.lf 20846478 20846478))) (.spC (.spT (.lf 25920651 25920651) (.lf 28455787 28455945)) (.spT (.lf 25920185 25920185) (.lf 28455787 28455945)))) (.spT (.spC (.spT (.spC (.spT (.lf 14504206 14504206) (.lf 15768248 15768406)) (.spT (.lf 14504141 14504141) (.lf 15768248 15768406))) (.lf 20846228 20846228)) (.spT (.spC (.spT (.lf 14504097 14504097) (.lf 15768248 15768406)) (.spT (.lf 14504076 14504076) (.lf 15768248 15768406))) (.lf 20846103 20846103))) (.spC (.spT (.lf 25919874 25919874) (.lf 28455787 28455945)) (.spT (.lf 25919719 25919719) (.lf 28455787 28455945)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246738898592300259390538121216, 0, true⟩) (by decide +kernel) c4_B0a_sub_227_p0 c4_B0a_sub_227_p1) c4_B0a_sub_227_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246893641097210931924900511744, 0, true⟩) (by decide +kernel) c4_B0a_sub_227_p3 c4_B0a_sub_227_p4) c4_B0a_sub_227_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247048383602121604459262902272, 0, true⟩) (by decide +kernel) c4_B0a_sub_227_p6 c4_B0a_sub_227_p7) c4_B0a_sub_227_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247203126107032276993625292800, 0, true⟩) (by decide +kernel) c4_B0a_sub_227_p9 c4_B0a_sub_227_p10) c4_B0a_sub_227_p11)))

private theorem c4_B0a_sub_228_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40580898 40580898) (.lf 51247832 51247832)) (.spT (.lf 40515530 40515530) (.lf 51165282 51165282))) (.spC (.spT (.lf 40451439 40451439) (.lf 51084344 51084344)) (.spT (.lf 40388612 40388612) (.lf 51005003 51005003)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_228_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40327036 40327036) (.lf 50927241 50927241)) (.spT (.lf 40266699 40266699) (.lf 50851044 50851044))) (.spC (.spT (.lf 40207589 40207589) (.lf 50776397 50776397)) (.spT (.lf 40149695 40149695) (.lf 50703285 50703285)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_228_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40093005 40093005) (.lf 50631694 50631694)) (.spT (.lf 40037509 40037509) (.lf 50561611 50561611))) (.spC (.spT (.lf 39983196 39983196) (.lf 50493021 50493021)) (.spT (.lf 39930055 39930055) (.lf 50425912 50425912)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_228_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39878077 39878077) (.lf 50360271 50360271)) (.spT (.lf 39827251 39827251) (.lf 50296085 50296085))) (.spC (.spT (.lf 39777568 39777568) (.lf 50233342 50233342)) (.spT (.lf 39729019 39729019) (.lf 50172032 50172032)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_228_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39681594 39681594) (.lf 50112141 50112141)) (.spT (.lf 39635285 39635285) (.lf 50053659 50053659))) (.spC (.spT (.lf 39590082 39590082) (.lf 49996575 49996575)) (.spT (.lf 39545979 39545979) (.lf 49940879 49940879)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_228_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39502966 39502966) (.lf 49886560 49886560)) (.spT (.lf 39461036 39461036) (.lf 49833608 49833608))) (.spC (.spT (.lf 39420182 39420182) (.lf 49782015 49782015)) (.spT (.lf 39380394 39380394) (.lf 49731769 49731769)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_228_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39341668 39341668) (.lf 49682863 49682863)) (.spT (.lf 39303995 39303995) (.lf 49635288 49635288))) (.spC (.spT (.lf 39267369 39267369) (.lf 49589034 49589034)) (.spT (.lf 39231783 39231783) (.lf 49544094 49544094)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_228_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39197231 39197231) (.lf 49500460 49500460)) (.spT (.lf 39163706 39163706) (.lf 49458123 49458123))) (.spC (.spT (.lf 39131204 39131204) (.lf 49417077 49417077)) (.spT (.lf 39099717 39099717) (.lf 49377314 49377314)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_228 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40580898 40580898) (.lf 51247832 51247832)) (.spT (.lf 40515530 40515530) (.lf 51165282 51165282))) (.spC (.spT (.lf 40451439 40451439) (.lf 51084344 51084344)) (.spT (.lf 40388612 40388612) (.lf 51005003 51005003)))) (.spC (.spC (.spT (.lf 40327036 40327036) (.lf 50927241 50927241)) (.spT (.lf 40266699 40266699) (.lf 50851044 50851044))) (.spC (.spT (.lf 40207589 40207589) (.lf 50776397 50776397)) (.spT (.lf 40149695 40149695) (.lf 50703285 50703285))))) (.spC (.spC (.spC (.spT (.lf 40093005 40093005) (.lf 50631694 50631694)) (.spT (.lf 40037509 40037509) (.lf 50561611 50561611))) (.spC (.spT (.lf 39983196 39983196) (.lf 50493021 50493021)) (.spT (.lf 39930055 39930055) (.lf 50425912 50425912)))) (.spC (.spC (.spT (.lf 39878077 39878077) (.lf 50360271 50360271)) (.spT (.lf 39827251 39827251) (.lf 50296085 50296085))) (.spC (.spT (.lf 39777568 39777568) (.lf 50233342 50233342)) (.spT (.lf 39729019 39729019) (.lf 50172032 50172032)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39681594 39681594) (.lf 50112141 50112141)) (.spT (.lf 39635285 39635285) (.lf 50053659 50053659))) (.spC (.spT (.lf 39590082 39590082) (.lf 49996575 49996575)) (.spT (.lf 39545979 39545979) (.lf 49940879 49940879)))) (.spC (.spC (.spT (.lf 39502966 39502966) (.lf 49886560 49886560)) (.spT (.lf 39461036 39461036) (.lf 49833608 49833608))) (.spC (.spT (.lf 39420182 39420182) (.lf 49782015 49782015)) (.spT (.lf 39380394 39380394) (.lf 49731769 49731769))))) (.spC (.spC (.spC (.spT (.lf 39341668 39341668) (.lf 49682863 49682863)) (.spT (.lf 39303995 39303995) (.lf 49635288 49635288))) (.spC (.spT (.lf 39267369 39267369) (.lf 49589034 49589034)) (.spT (.lf 39231783 39231783) (.lf 49544094 49544094)))) (.spC (.spC (.spT (.lf 39197231 39197231) (.lf 49500460 49500460)) (.spT (.lf 39163706 39163706) (.lf 49458123 49458123))) (.spC (.spT (.lf 39131204 39131204) (.lf 49417077 49417077)) (.spT (.lf 39099717 39099717) (.lf 49377314 49377314))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B0a_sub_228_p0 c4_B0a_sub_228_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B0a_sub_228_p2 c4_B0a_sub_228_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B0a_sub_228_p4 c4_B0a_sub_228_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B0a_sub_228_p6 c4_B0a_sub_228_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14548033 14548033) (.lf 15814504 15826087)) (.spT (.lf 14546655 14546655) (.lf 15814504 15826087))) (.lf 20908276 20908276)) (.spT (.spC (.spT (.lf 14545299 14545299) (.lf 15814501 15818365)) (.spT (.lf 14543965 14543965) (.lf 15806783 15818365))) (.lf 20904377 20904377))) (.spC (.spT (.lf 25997023 25997023) (.lf 28525327 28550838)) (.spT (.lf 25992176 25992176) (.lf 28525327 28550838)))) (.spT (.spC (.spT (.spC (.spT (.lf 14542653 14542653) (.lf 15806783 15818365)) (.spT (.lf 14541363 14541363) (.lf 15806783 15818365))) (.lf 20900606 20900606)) (.spT (.spC (.spT (.lf 14540095 14540095) (.lf 15806779 15818361)) (.spT (.lf 14538850 14538850) (.lf 15806779 15810647))) (.lf 20896962 20896962))) (.spC (.spT (.lf 25987487 25987487) (.lf 28525320 28536902)) (.spT (.lf 25982956 25982956) (.lf 28511399 28536902))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14537626 14537626) (.lf 15806779 15810647)) (.spT (.lf 14536425 14536425) (.lf 15799064 15810647))) (.lf 20893445 20893445)) (.spT (.spC (.spT (.lf 14535246 14535246) (.lf 15799064 15810647)) (.spT (.lf 14534089 14534089) (.lf 15799064 15810647))) (.lf 20890056 20890056))) (.spC (.spT (.lf 25978583 25978583) (.lf 28511399 28522981)) (.spT (.lf 25974368 25974368) (.lf 28511399 28522981)))) (.spT (.spC (.spT (.spC (.spT (.lf 14532953 14532953) (.lf 15799068 15809408)) (.spT (.lf 14531840 14531840) (.lf 15799068 15809408))) (.lf 20886792 20886792)) (.spT (.spC (.spT (.lf 14530749 14530749) (.lf 15799064 15802936)) (.spT (.lf 14529680 14529680) (.lf 15799064 15802936))) (.lf 20883656 20883656))) (.spC (.spT (.lf 25970311 25970311) (.lf 28497484 28522981)) (.spT (.lf 25966411 25966411) (.lf 28497484 28509066)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14528633 14528633) (.lf 15791357 15802940)) (.spT (.lf 14527608 14527608) (.lf 15791357 15802940))) (.lf 20880646 20880646)) (.spT (.spC (.spT (.lf 14526604 14526604) (.lf 15791357 15801698)) (.spT (.lf 14525623 14525623) (.lf 15791357 15801698))) (.lf 20877762 20877762))) (.spC (.spT (.lf 25962669 25962669) (.lf 28497484 28509066)) (.spT (.lf 25959083 25959083) (.lf 28497484 28509066)))) (.spT (.spC (.spT (.spC (.spT (.lf 14524664 14524664) (.lf 15791357 15793988)) (.spT (.lf 14523727 14523727) (.lf 15791357 15793988))) (.lf 20875005 20875005)) (.spT (.spC (.spT (.lf 14522811 14522811) (.lf 15791354 15795229)) (.spT (.lf 14521918 14521918) (.lf 15791354 15795229))) (.lf 20872374 20872374))) (.spC (.spT (.lf 25955655 25955655) (.lf 28483576 28495158)) (.spT (.lf 25952383 25952383) (.lf 28483576 28495158))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14521046 14521046) (.lf 15791354 15795229)) (.spT (.lf 14520197 14520197) (.lf 15783647 15787522))) (.lf 20869868 20869868)) (.spT (.spC (.spT (.lf 14519369 14519369) (.lf 15783647 15793988)) (.spT (.lf 14518563 14518563) (.lf 15783647 15786281))) (.lf 20867489 20867489))) (.spC (.spT (.lf 25949268 25949268) (.lf 28483569 28495151)) (.spT (.lf 25946310 25946310) (.lf 28483569 28495151)))) (.spT (.spC (.spT (.spC (.spT (.lf 14517779 14517779) (.lf 15783647 15786281)) (.spT (.lf 14517017 14517017) (.lf 15783647 15786281))) (.lf 20865236 20865236)) (.spT (.spC (.spT (.lf 14516277 14516277) (.lf 15783647 15786281)) (.spT (.lf 14515558 14515558) (.lf 15783647 15786281))) (.lf 20863108 20863108))) (.spC (.spT (.lf 25943508 25943508) (.lf 28469668 28481250)) (.spT (.lf 25940862 25940862) (.lf 28469668 28481250)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14514862 14514862) (.lf 15783651 15785053)) (.spT (.lf 14514187 14514187) (.lf 15783651 15785053))) (.lf 20861106 20861106)) (.spT (.spC (.spT (.lf 14513534 14513534) (.lf 15783651 15785053)) (.spT (.lf 14512903 14512903) (.lf 15775948 15785053))) (.lf 20859229 20859229))) (.spC (.spT (.lf 25938372 25938372) (.lf 28469681 28483740)) (.spT (.lf 25936039 25936039) (.lf 28469681 28483740)))) (.spT (.spC (.spT (.spC (.spT (.lf 14512294 14512294) (.lf 15775951 15778585)) (.spT (.lf 14511707 14511707) (.lf 15775951 15778585))) (.lf 20857478 20857478)) (.spT (.spC (.spT (.lf 14511141 14511141) (.lf 15775951 15778585)) (.spT (.lf 14510597 14510597) (.lf 15775951 15778585))) (.lf 20855852 20855852))) (.spC (.spT (.lf 25933862 25933862) (.lf 28469681 28481258)) (.spT (.lf 25931840 25931840) (.lf 28455787 28467364))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14510075 14510075) (.lf 15775951 15778585)) (.spT (.lf 14509575 14509575) (.lf 15775951 15778585))) (.lf 20854351 20854351)) (.spT (.spC (.spT (.lf 14509097 14509097) (.lf 15775951 15778585)) (.spT (.lf 14508640 14508640) (.lf 15775951 15778585))) (.lf 20852976 20852976))) (.spC (.spT (.lf 25929975 25929975) (.lf 28455787 28467364)) (.spT (.lf 25928265 25928265) (.lf 28455787 28467364)))) (.spT (.spC (.spT (.spC (.spT (.lf 14508205 14508205) (.lf 15775951 15776109)) (.spT (.lf 14507792 14507792) (.lf 15775951 15776109))) (.lf 20851726 20851726)) (.spT (.spC (.spT (.lf 14507401 14507401) (.lf 15775951 15776109)) (.spT (.lf 14507031 14507031) (.lf 15775951 15776109))) (.lf 20850601 20850601))) (.spC (.spT (.lf 25926710 25926710) (.lf 28455787 28469839)) (.spT (.lf 25925312 25925312) (.lf 28455787 28455945)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14506684 14506684) (.lf 15775948 15777349)) (.spT (.lf 14506358 14506358) (.lf 15775948 15777349))) (.lf 20849602 20849602)) (.spT (.spC (.spT (.lf 14506053 14506053) (.lf 15775948 15776105)) (.spT (.lf 14505771 14505771) (.lf 15775948 15776105))) (.lf 20848727 20848727))) (.spC (.spT (.lf 25924069 25924069) (.lf 28455787 28455945)) (.spT (.lf 25922981 25922981) (.lf 28455787 28455945)))) (.spT (.spC (.spT (.spC (.spT (.lf 14505510 14505510) (.lf 15775948 15776105)) (.spT (.lf 14505271 14505271) (.lf 15775948 15776105))) (.lf 20847977 20847977)) (.spT (.spC (.spT (.lf 14505054 14505054) (.lf 15775948 15776105)) (.spT (.lf 14504858 14504858) (.lf 15775948 15776105))) (.lf 20847353 20847353))) (.spC (.spT (.lf 25922049 25922049) (.lf 28455787 28455945)) (.spT (.lf 25921272 25921272) (.lf 28455787 28455945))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14504684 14504684) (.lf 15775948 15776105)) (.spT (.lf 14504532 14504532) (.lf 15768248 15768406))) (.lf 20846853 20846853)) (.spT (.spC (.spT (.lf 14504402 14504402) (.lf 15768248 15768406)) (.spT (.lf 14504293 14504293) (.lf 15768248 15768406))) (.lf 20846478 20846478))) (.spC (.spT (.lf 25920651 25920651) (.lf 28455787 28455945)) (.spT (.lf 25920185 25920185) (.lf 28455787 28455945)))) (.spT (.spC (.spT (.spC (.spT (.lf 14504206 14504206) (.lf 15768248 15768406)) (.spT (.lf 14504141 14504141) (.lf 15768248 15768406))) (.lf 20846228 20846228)) (.spT (.spC (.spT (.lf 14504097 14504097) (.lf 15768248 15768406)) (.spT (.lf 14504076 14504076) (.lf 15768248 15768406))) (.lf 20846103 20846103))) (.spC (.spT (.lf 25919874 25919874) (.lf 28455787 28455945)) (.spT (.lf 25919719 25919719) (.lf 28455787 28455945)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40580898 40580898) (.lf 51247832 51247832)) (.spT (.lf 40515530 40515530) (.lf 51165282 51165282))) (.spC (.spT (.lf 40451439 40451439) (.lf 51084344 51084344)) (.spT (.lf 40388612 40388612) (.lf 51005003 51005003)))) (.spC (.spC (.spT (.lf 40327036 40327036) (.lf 50927241 50927241)) (.spT (.lf 40266699 40266699) (.lf 50851044 50851044))) (.spC (.spT (.lf 40207589 40207589) (.lf 50776397 50776397)) (.spT (.lf 40149695 40149695) (.lf 50703285 50703285))))) (.spC (.spC (.spC (.spT (.lf 40093005 40093005) (.lf 50631694 50631694)) (.spT (.lf 40037509 40037509) (.lf 50561611 50561611))) (.spC (.spT (.lf 39983196 39983196) (.lf 50493021 50493021)) (.spT (.lf 39930055 39930055) (.lf 50425912 50425912)))) (.spC (.spC (.spT (.lf 39878077 39878077) (.lf 50360271 50360271)) (.spT (.lf 39827251 39827251) (.lf 50296085 50296085))) (.spC (.spT (.lf 39777568 39777568) (.lf 50233342 50233342)) (.spT (.lf 39729019 39729019) (.lf 50172032 50172032)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39681594 39681594) (.lf 50112141 50112141)) (.spT (.lf 39635285 39635285) (.lf 50053659 50053659))) (.spC (.spT (.lf 39590082 39590082) (.lf 49996575 49996575)) (.spT (.lf 39545979 39545979) (.lf 49940879 49940879)))) (.spC (.spC (.spT (.lf 39502966 39502966) (.lf 49886560 49886560)) (.spT (.lf 39461036 39461036) (.lf 49833608 49833608))) (.spC (.spT (.lf 39420182 39420182) (.lf 49782015 49782015)) (.spT (.lf 39380394 39380394) (.lf 49731769 49731769))))) (.spC (.spC (.spC (.spT (.lf 39341668 39341668) (.lf 49682863 49682863)) (.spT (.lf 39303995 39303995) (.lf 49635288 49635288))) (.spC (.spT (.lf 39267369 39267369) (.lf 49589034 49589034)) (.spT (.lf 39231783 39231783) (.lf 49544094 49544094)))) (.spC (.spC (.spT (.lf 39197231 39197231) (.lf 49500460 49500460)) (.spT (.lf 39163706 39163706) (.lf 49458123 49458123))) (.spC (.spT (.lf 39131204 39131204) (.lf 49417077 49417077)) (.spT (.lf 39099717 39099717) (.lf 49377314 49377314))))))) = true) :=
  ⟨c4_B0a_sub_224, c4_B0a_sub_225, c4_B0a_sub_226, c4_B0a_sub_227, c4_B0a_sub_228⟩
