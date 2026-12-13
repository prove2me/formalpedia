-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:09:25.338978+00:00
-- url     : https://prove2.me/submissions/04a16924-85bc-4167-a775-a86866f0f15a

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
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

private theorem c4_B12_sub_36_p0 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9515059 17984918) (.lf 11489882 21665271)) (.spT (.lf 9486991 17849785) (.lf 11455989 21608782))) (.lf 15425289 29103002)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p1 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9473101 17787182) (.lf 11439216 21540675)) (.spT (.lf 9454416 17738179) (.lf 11416653 21484268))) (.lf 15402705 28990079)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p2 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9395642 17679702) (.lf 11399451 21420147)) (.spT (.lf 9386564 17628246) (.lf 11388437 21365077))) (.lf 15357682 28870038)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p3 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9358032 17581993) (.lf 11353820 21307465)) (.spT (.lf 9304568 17530091) (.lf 11342711 21251918))) (.lf 15327716 28765156)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p4 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9286412 17471932) (.lf 11320578 21186497)) (.spT (.lf 9268221 17335501) (.lf 11298403 21131058))) (.lf 15297808 28660448)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p5 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9245576 17288144) (.lf 11270797 21074428)) (.spT (.lf 9236494 17236506) (.lf 11259726 21019070))) (.lf 15275421 28548513)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p6 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9215589 17188567) (.lf 11234242 20962570)) (.spT (.lf 9197660 17141268) (.lf 11212385 20907929))) (.lf 15238167 28451677)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p7 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9188687 17103986) (.lf 11201447 20866972)) (.spT (.lf 9170775 17045816) (.lf 11179611 20801467))) (.lf 15223301 28347611)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p8 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9153027 17004682) (.lf 11157976 20753065)) (.spT (.lf 9135150 16957521) (.lf 11136183 20698583))) (.lf 15193840 28251917)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p9 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9082788 16868722) (.lf 11125329 20649595)) (.spT (.lf 9065031 16821738) (.lf 11103579 20595219))) (.lf 15164194 28155566)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p10 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9047343 16772854) (.lf 11081913 20538973)) (.spT (.lf 9038482 16733126) (.lf 11071059 20495557))) (.lf 15134605 28052005)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p11 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9020812 16680948) (.lf 11049415 20436023)) (.spT (.lf 9003106 16601868) (.lf 11027728 20392649))) (.lf 15119839 27963412)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p12 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8972823 16574870) (.lf 11016991 20340443)) (.spT (.lf 8933719 16517504) (.lf 10995346 20297155))) (.lf 15090279 27874761)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p13 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8920611 16469139) (.lf 10979213 20243243)) (.spT (.lf 8907434 16394048) (.lf 10962996 20205403))) (.lf 15075557 27786428)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p14 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8890062 16349730) (.lf 10941615 20153651)) (.spT (.lf 8872528 16314070) (.lf 10920034 20110488))) (.lf 15046156 27698309)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_36_p15 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8872716 16262259) (.lf 10920266 20058758)) (.spT (.lf 8855215 16226669) (.lf 10898727 20015680))) (.lf 15016797 27610234)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_36 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9515059 17984918) (.lf 11489882 21665271)) (.spT (.lf 9486991 17849785) (.lf 11455989 21608782))) (.lf 15425289 29103002)) (.spT (.spC (.spT (.lf 9473101 17787182) (.lf 11439216 21540675)) (.spT (.lf 9454416 17738179) (.lf 11416653 21484268))) (.lf 15402705 28990079))) (.spC (.spT (.spC (.spT (.lf 9395642 17679702) (.lf 11399451 21420147)) (.spT (.lf 9386564 17628246) (.lf 11388437 21365077))) (.lf 15357682 28870038)) (.spT (.spC (.spT (.lf 9358032 17581993) (.lf 11353820 21307465)) (.spT (.lf 9304568 17530091) (.lf 11342711 21251918))) (.lf 15327716 28765156)))) (.spC (.spC (.spT (.spC (.spT (.lf 9286412 17471932) (.lf 11320578 21186497)) (.spT (.lf 9268221 17335501) (.lf 11298403 21131058))) (.lf 15297808 28660448)) (.spT (.spC (.spT (.lf 9245576 17288144) (.lf 11270797 21074428)) (.spT (.lf 9236494 17236506) (.lf 11259726 21019070))) (.lf 15275421 28548513))) (.spC (.spT (.spC (.spT (.lf 9215589 17188567) (.lf 11234242 20962570)) (.spT (.lf 9197660 17141268) (.lf 11212385 20907929))) (.lf 15238167 28451677)) (.spT (.spC (.spT (.lf 9188687 17103986) (.lf 11201447 20866972)) (.spT (.lf 9170775 17045816) (.lf 11179611 20801467))) (.lf 15223301 28347611))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9153027 17004682) (.lf 11157976 20753065)) (.spT (.lf 9135150 16957521) (.lf 11136183 20698583))) (.lf 15193840 28251917)) (.spT (.spC (.spT (.lf 9082788 16868722) (.lf 11125329 20649595)) (.spT (.lf 9065031 16821738) (.lf 11103579 20595219))) (.lf 15164194 28155566))) (.spC (.spT (.spC (.spT (.lf 9047343 16772854) (.lf 11081913 20538973)) (.spT (.lf 9038482 16733126) (.lf 11071059 20495557))) (.lf 15134605 28052005)) (.spT (.spC (.spT (.lf 9020812 16680948) (.lf 11049415 20436023)) (.spT (.lf 9003106 16601868) (.lf 11027728 20392649))) (.lf 15119839 27963412)))) (.spC (.spC (.spT (.spC (.spT (.lf 8972823 16574870) (.lf 11016991 20340443)) (.spT (.lf 8933719 16517504) (.lf 10995346 20297155))) (.lf 15090279 27874761)) (.spT (.spC (.spT (.lf 8920611 16469139) (.lf 10979213 20243243)) (.spT (.lf 8907434 16394048) (.lf 10962996 20205403))) (.lf 15075557 27786428))) (.spC (.spT (.spC (.spT (.lf 8890062 16349730) (.lf 10941615 20153651)) (.spT (.lf 8872528 16314070) (.lf 10920034 20110488))) (.lf 15046156 27698309)) (.spT (.spC (.spT (.lf 8872716 16262259) (.lf 10920266 20058758)) (.spT (.lf 8855215 16226669) (.lf 10898727 20015680))) (.lf 15016797 27610234)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) c4_B12_sub_36_p0 c4_B12_sub_36_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) c4_B12_sub_36_p2 c4_B12_sub_36_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) c4_B12_sub_36_p4 c4_B12_sub_36_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) c4_B12_sub_36_p6 c4_B12_sub_36_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) c4_B12_sub_36_p8 c4_B12_sub_36_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) c4_B12_sub_36_p10 c4_B12_sub_36_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) c4_B12_sub_36_p12 c4_B12_sub_36_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) c4_B12_sub_36_p14 c4_B12_sub_36_p15))))

private theorem c4_B12_sub_37_p0 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8843267 16142019) (.lf 10884021 19968432)) (.spT (.lf 8830294 16105054) (.lf 10868054 19925854))) (.lf 15002133 27522836)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p1 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8812295 16066511) (.lf 10845902 19879523)) (.spT (.lf 8719097 16017610) (.lf 10835382 19826924))) (.lf 14987497 27449655)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p2 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8706316 15974777) (.lf 10819500 19778507)) (.spT (.lf 8689411 15950650) (.lf 10798491 19746994))) (.lf 14965528 27369055)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p3 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8685129 15904316) (.lf 10793170 19698790)) (.spT (.lf 8668248 15869735) (.lf 10772192 19656834))) (.lf 14943617 27288713)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p4 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8651417 15843266) (.lf 10751275 19623011)) (.spT (.lf 8642984 15794555) (.lf 10740796 19570617))) (.lf 14929137 27216059)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p5 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8550716 15676883) (.lf 10730310 19533088)) (.spT (.lf 8542377 15638789) (.lf 10719846 19491234))) (.lf 14907290 27135951)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p6 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8534021 15605055) (.lf 10709360 19453731)) (.spT (.lf 8517369 15570772) (.lf 10688463 19411939))) (.lf 14885442 27055900)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p7 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8509060 15530241) (.lf 10678036 19367660)) (.spT (.lf 8496583 15499335) (.lf 10662379 19331127))) (.lf 14870920 26983289)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p8 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8492586 15470279) (.lf 10657362 19300268)) (.spT (.lf 8475966 15430848) (.lf 10636507 19253342))) (.lf 14856652 26919017)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p9 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8550705 15392405) (.lf 10626119 19211167)) (.spT (.lf 8451086 15358222) (.lf 10605284 19169496))) (.lf 14842143 26853729)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p10 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8524080 15328998) (.lf 10593032 19135869)) (.spT (.lf 8433119 15296667) (.lf 10582737 19099838))) (.lf 14827688 26781396)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p11 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8426328 15185086) (.lf 10574216 19067805)) (.spT (.lf 8418043 15147314) (.lf 10563818 19026216))) (.lf 14813215 26716267)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p12 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8409814 15114226) (.lf 10553492 18989336)) (.spT (.lf 8393259 15090692) (.lf 10532717 18958174))) (.lf 14798734 26651095)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p13 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8385067 15057728) (.lf 10522437 18921436)) (.spT (.lf 8368528 15023841) (.lf 10501682 18879927))) (.lf 14784290 26586094)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p14 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8367541 14985653) (.lf 10500444 18841285)) (.spT (.lf 8359370 14958655) (.lf 10490190 18810522))) (.lf 14769855 26521109)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_37_p15 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8343043 14932323) (.lf 10469701 18776666)) (.spT (.lf 8334880 14895107) (.lf 10459457 18735689))) (.lf 14755432 26448991)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_37 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8843267 16142019) (.lf 10884021 19968432)) (.spT (.lf 8830294 16105054) (.lf 10868054 19925854))) (.lf 15002133 27522836)) (.spT (.spC (.spT (.lf 8812295 16066511) (.lf 10845902 19879523)) (.spT (.lf 8719097 16017610) (.lf 10835382 19826924))) (.lf 14987497 27449655))) (.spC (.spT (.spC (.spT (.lf 8706316 15974777) (.lf 10819500 19778507)) (.spT (.lf 8689411 15950650) (.lf 10798491 19746994))) (.lf 14965528 27369055)) (.spT (.spC (.spT (.lf 8685129 15904316) (.lf 10793170 19698790)) (.spT (.lf 8668248 15869735) (.lf 10772192 19656834))) (.lf 14943617 27288713)))) (.spC (.spC (.spT (.spC (.spT (.lf 8651417 15843266) (.lf 10751275 19623011)) (.spT (.lf 8642984 15794555) (.lf 10740796 19570617))) (.lf 14929137 27216059)) (.spT (.spC (.spT (.lf 8550716 15676883) (.lf 10730310 19533088)) (.spT (.lf 8542377 15638789) (.lf 10719846 19491234))) (.lf 14907290 27135951))) (.spC (.spT (.spC (.spT (.lf 8534021 15605055) (.lf 10709360 19453731)) (.spT (.lf 8517369 15570772) (.lf 10688463 19411939))) (.lf 14885442 27055900)) (.spT (.spC (.spT (.lf 8509060 15530241) (.lf 10678036 19367660)) (.spT (.lf 8496583 15499335) (.lf 10662379 19331127))) (.lf 14870920 26983289))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8492586 15470279) (.lf 10657362 19300268)) (.spT (.lf 8475966 15430848) (.lf 10636507 19253342))) (.lf 14856652 26919017)) (.spT (.spC (.spT (.lf 8550705 15392405) (.lf 10626119 19211167)) (.spT (.lf 8451086 15358222) (.lf 10605284 19169496))) (.lf 14842143 26853729))) (.spC (.spT (.spC (.spT (.lf 8524080 15328998) (.lf 10593032 19135869)) (.spT (.lf 8433119 15296667) (.lf 10582737 19099838))) (.lf 14827688 26781396)) (.spT (.spC (.spT (.lf 8426328 15185086) (.lf 10574216 19067805)) (.spT (.lf 8418043 15147314) (.lf 10563818 19026216))) (.lf 14813215 26716267)))) (.spC (.spC (.spT (.spC (.spT (.lf 8409814 15114226) (.lf 10553492 18989336)) (.spT (.lf 8393259 15090692) (.lf 10532717 18958174))) (.lf 14798734 26651095)) (.spT (.spC (.spT (.lf 8385067 15057728) (.lf 10522437 18921436)) (.spT (.lf 8368528 15023841) (.lf 10501682 18879927))) (.lf 14784290 26586094))) (.spC (.spT (.spC (.spT (.lf 8367541 14985653) (.lf 10500444 18841285)) (.spT (.lf 8359370 14958655) (.lf 10490190 18810522))) (.lf 14769855 26521109)) (.spT (.spC (.spT (.lf 8343043 14932323) (.lf 10469701 18776666)) (.spT (.lf 8334880 14895107) (.lf 10459457 18735689))) (.lf 14755432 26448991)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) c4_B12_sub_37_p0 c4_B12_sub_37_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) c4_B12_sub_37_p2 c4_B12_sub_37_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) c4_B12_sub_37_p4 c4_B12_sub_37_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) c4_B12_sub_37_p6 c4_B12_sub_37_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) c4_B12_sub_37_p8 c4_B12_sub_37_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) c4_B12_sub_37_p10 c4_B12_sub_37_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) c4_B12_sub_37_p12 c4_B12_sub_37_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) c4_B12_sub_37_p14 c4_B12_sub_37_p15))))

private theorem c4_B12_sub_38_p0 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 31387714 63281797) (.lf 31387714 63281797)) (.spC (.lf 31265344 62425212) (.lf 31265344 62425212))) (.spC (.spC (.lf 31204160 61752897) (.lf 31204160 61752897)) (.spC (.lf 31143333 61083802) (.lf 31143333 61083802)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_38_p1 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 31128601 60523636) (.lf 31128601 60523636)) (.spC (.lf 31128601 60022052) (.lf 31128601 60022052))) (.spC (.lf 31159000 59398872) (.lf 31159000 59398872))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_38_p2 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 31264513 58715309) (.lf 31264513 58715309)) (.spC (.lf 31386879 58164662) (.lf 31386879 58164662))) (.spC (.spC (.lf 31570428 57735182) (.lf 31570428 57735182)) (.spC (.lf 31787088 57394716) (.lf 31787088 57394716)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_38 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 31387714 63281797) (.lf 31387714 63281797)) (.spC (.lf 31265344 62425212) (.lf 31265344 62425212))) (.spC (.spC (.lf 31204160 61752897) (.lf 31204160 61752897)) (.spC (.lf 31143333 61083802) (.lf 31143333 61083802)))) (.spC (.spC (.spC (.lf 31128601 60523636) (.lf 31128601 60523636)) (.spC (.lf 31128601 60022052) (.lf 31128601 60022052))) (.spC (.lf 31159000 59398872) (.lf 31159000 59398872)))) (.spC (.spC (.spC (.lf 31264513 58715309) (.lf 31264513 58715309)) (.spC (.lf 31386879 58164662) (.lf 31386879 58164662))) (.spC (.spC (.lf 31570428 57735182) (.lf 31570428 57735182)) (.spC (.lf 31787088 57394716) (.lf 31787088 57394716))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B12_sub_38_p0 c4_B12_sub_38_p1) c4_B12_sub_38_p2)

private theorem c4_B12_sub_39_p0 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 52874671 106361359) (.lf 52874671 106361359)) (.spC (.lf 53289375 105324600) (.lf 53289375 105324600))) (.spC (.spC (.lf 53809795 104593563) (.lf 53809795 104593563)) (.spC (.lf 54444095 104064980) (.lf 54444095 104064980)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_39_p1 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 55084349 103783700) (.lf 55084349 103783700)) (.spC (.lf 55787784 103621369) (.lf 55787784 103621369))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_39_p2 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 56473209 103538116) (.lf 56473209 103538116)) (.spC (.spC (.lf 56999244 103537939) (.lf 56999244 103537939)) (.spC (.lf 57362296 103565867) (.lf 57362296 103565867)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_39 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 52874671 106361359) (.lf 52874671 106361359)) (.spC (.lf 53289375 105324600) (.lf 53289375 105324600))) (.spC (.spC (.lf 53809795 104593563) (.lf 53809795 104593563)) (.spC (.lf 54444095 104064980) (.lf 54444095 104064980)))) (.spC (.spC (.spC (.lf 55084349 103783700) (.lf 55084349 103783700)) (.spC (.lf 55787784 103621369) (.lf 55787784 103621369))) (.spC (.spC (.lf 56473209 103538116) (.lf 56473209 103538116)) (.spC (.spC (.lf 56999244 103537939) (.lf 56999244 103537939)) (.spC (.lf 57362296 103565867) (.lf 57362296 103565867)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B12_sub_39_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B12_sub_39_p1 c4_B12_sub_39_p2))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9515059 17984918) (.lf 11489882 21665271)) (.spT (.lf 9486991 17849785) (.lf 11455989 21608782))) (.lf 15425289 29103002)) (.spT (.spC (.spT (.lf 9473101 17787182) (.lf 11439216 21540675)) (.spT (.lf 9454416 17738179) (.lf 11416653 21484268))) (.lf 15402705 28990079))) (.spC (.spT (.spC (.spT (.lf 9395642 17679702) (.lf 11399451 21420147)) (.spT (.lf 9386564 17628246) (.lf 11388437 21365077))) (.lf 15357682 28870038)) (.spT (.spC (.spT (.lf 9358032 17581993) (.lf 11353820 21307465)) (.spT (.lf 9304568 17530091) (.lf 11342711 21251918))) (.lf 15327716 28765156)))) (.spC (.spC (.spT (.spC (.spT (.lf 9286412 17471932) (.lf 11320578 21186497)) (.spT (.lf 9268221 17335501) (.lf 11298403 21131058))) (.lf 15297808 28660448)) (.spT (.spC (.spT (.lf 9245576 17288144) (.lf 11270797 21074428)) (.spT (.lf 9236494 17236506) (.lf 11259726 21019070))) (.lf 15275421 28548513))) (.spC (.spT (.spC (.spT (.lf 9215589 17188567) (.lf 11234242 20962570)) (.spT (.lf 9197660 17141268) (.lf 11212385 20907929))) (.lf 15238167 28451677)) (.spT (.spC (.spT (.lf 9188687 17103986) (.lf 11201447 20866972)) (.spT (.lf 9170775 17045816) (.lf 11179611 20801467))) (.lf 15223301 28347611))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9153027 17004682) (.lf 11157976 20753065)) (.spT (.lf 9135150 16957521) (.lf 11136183 20698583))) (.lf 15193840 28251917)) (.spT (.spC (.spT (.lf 9082788 16868722) (.lf 11125329 20649595)) (.spT (.lf 9065031 16821738) (.lf 11103579 20595219))) (.lf 15164194 28155566))) (.spC (.spT (.spC (.spT (.lf 9047343 16772854) (.lf 11081913 20538973)) (.spT (.lf 9038482 16733126) (.lf 11071059 20495557))) (.lf 15134605 28052005)) (.spT (.spC (.spT (.lf 9020812 16680948) (.lf 11049415 20436023)) (.spT (.lf 9003106 16601868) (.lf 11027728 20392649))) (.lf 15119839 27963412)))) (.spC (.spC (.spT (.spC (.spT (.lf 8972823 16574870) (.lf 11016991 20340443)) (.spT (.lf 8933719 16517504) (.lf 10995346 20297155))) (.lf 15090279 27874761)) (.spT (.spC (.spT (.lf 8920611 16469139) (.lf 10979213 20243243)) (.spT (.lf 8907434 16394048) (.lf 10962996 20205403))) (.lf 15075557 27786428))) (.spC (.spT (.spC (.spT (.lf 8890062 16349730) (.lf 10941615 20153651)) (.spT (.lf 8872528 16314070) (.lf 10920034 20110488))) (.lf 15046156 27698309)) (.spT (.spC (.spT (.lf 8872716 16262259) (.lf 10920266 20058758)) (.spT (.lf 8855215 16226669) (.lf 10898727 20015680))) (.lf 15016797 27610234)))))) = true) ∧
    (evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8843267 16142019) (.lf 10884021 19968432)) (.spT (.lf 8830294 16105054) (.lf 10868054 19925854))) (.lf 15002133 27522836)) (.spT (.spC (.spT (.lf 8812295 16066511) (.lf 10845902 19879523)) (.spT (.lf 8719097 16017610) (.lf 10835382 19826924))) (.lf 14987497 27449655))) (.spC (.spT (.spC (.spT (.lf 8706316 15974777) (.lf 10819500 19778507)) (.spT (.lf 8689411 15950650) (.lf 10798491 19746994))) (.lf 14965528 27369055)) (.spT (.spC (.spT (.lf 8685129 15904316) (.lf 10793170 19698790)) (.spT (.lf 8668248 15869735) (.lf 10772192 19656834))) (.lf 14943617 27288713)))) (.spC (.spC (.spT (.spC (.spT (.lf 8651417 15843266) (.lf 10751275 19623011)) (.spT (.lf 8642984 15794555) (.lf 10740796 19570617))) (.lf 14929137 27216059)) (.spT (.spC (.spT (.lf 8550716 15676883) (.lf 10730310 19533088)) (.spT (.lf 8542377 15638789) (.lf 10719846 19491234))) (.lf 14907290 27135951))) (.spC (.spT (.spC (.spT (.lf 8534021 15605055) (.lf 10709360 19453731)) (.spT (.lf 8517369 15570772) (.lf 10688463 19411939))) (.lf 14885442 27055900)) (.spT (.spC (.spT (.lf 8509060 15530241) (.lf 10678036 19367660)) (.spT (.lf 8496583 15499335) (.lf 10662379 19331127))) (.lf 14870920 26983289))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8492586 15470279) (.lf 10657362 19300268)) (.spT (.lf 8475966 15430848) (.lf 10636507 19253342))) (.lf 14856652 26919017)) (.spT (.spC (.spT (.lf 8550705 15392405) (.lf 10626119 19211167)) (.spT (.lf 8451086 15358222) (.lf 10605284 19169496))) (.lf 14842143 26853729))) (.spC (.spT (.spC (.spT (.lf 8524080 15328998) (.lf 10593032 19135869)) (.spT (.lf 8433119 15296667) (.lf 10582737 19099838))) (.lf 14827688 26781396)) (.spT (.spC (.spT (.lf 8426328 15185086) (.lf 10574216 19067805)) (.spT (.lf 8418043 15147314) (.lf 10563818 19026216))) (.lf 14813215 26716267)))) (.spC (.spC (.spT (.spC (.spT (.lf 8409814 15114226) (.lf 10553492 18989336)) (.spT (.lf 8393259 15090692) (.lf 10532717 18958174))) (.lf 14798734 26651095)) (.spT (.spC (.spT (.lf 8385067 15057728) (.lf 10522437 18921436)) (.spT (.lf 8368528 15023841) (.lf 10501682 18879927))) (.lf 14784290 26586094))) (.spC (.spT (.spC (.spT (.lf 8367541 14985653) (.lf 10500444 18841285)) (.spT (.lf 8359370 14958655) (.lf 10490190 18810522))) (.lf 14769855 26521109)) (.spT (.spC (.spT (.lf 8343043 14932323) (.lf 10469701 18776666)) (.spT (.lf 8334880 14895107) (.lf 10459457 18735689))) (.lf 14755432 26448991)))))) = true) ∧
    (evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 31387714 63281797) (.lf 31387714 63281797)) (.spC (.lf 31265344 62425212) (.lf 31265344 62425212))) (.spC (.spC (.lf 31204160 61752897) (.lf 31204160 61752897)) (.spC (.lf 31143333 61083802) (.lf 31143333 61083802)))) (.spC (.spC (.spC (.lf 31128601 60523636) (.lf 31128601 60523636)) (.spC (.lf 31128601 60022052) (.lf 31128601 60022052))) (.spC (.lf 31159000 59398872) (.lf 31159000 59398872)))) (.spC (.spC (.spC (.lf 31264513 58715309) (.lf 31264513 58715309)) (.spC (.lf 31386879 58164662) (.lf 31386879 58164662))) (.spC (.spC (.lf 31570428 57735182) (.lf 31570428 57735182)) (.spC (.lf 31787088 57394716) (.lf 31787088 57394716))))) = true) ∧
    (evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 52874671 106361359) (.lf 52874671 106361359)) (.spC (.lf 53289375 105324600) (.lf 53289375 105324600))) (.spC (.spC (.lf 53809795 104593563) (.lf 53809795 104593563)) (.spC (.lf 54444095 104064980) (.lf 54444095 104064980)))) (.spC (.spC (.spC (.lf 55084349 103783700) (.lf 55084349 103783700)) (.spC (.lf 55787784 103621369) (.lf 55787784 103621369))) (.spC (.spC (.lf 56473209 103538116) (.lf 56473209 103538116)) (.spC (.spC (.lf 56999244 103537939) (.lf 56999244 103537939)) (.spC (.lf 57362296 103565867) (.lf 57362296 103565867)))))) = true) :=
  ⟨c4_B12_sub_36, c4_B12_sub_37, c4_B12_sub_38, c4_B12_sub_39⟩
