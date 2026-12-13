-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:55.804294+00:00
-- url     : https://prove2.me/submissions/1a21a6b7-db29-4e49-a752-340e46290a78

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_44_p0 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 593383864 793210470) (.lf 654768401 887844966)) (.spT (.lf 609246601 806239490) (.lf 672272111 903403819))) (.spC (.lf 899402089 1293319194) (.lf 899402089 1293319194))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_44_p1 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 623721429 819801789) (.lf 688244335 919274603)) (.lf 696405335 926075437)) (.lf 943516906 1340067548)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_44 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 593383864 793210470) (.lf 654768401 887844966)) (.spT (.lf 609246601 806239490) (.lf 672272111 903403819))) (.spC (.lf 899402089 1293319194) (.lf 899402089 1293319194))) (.spT (.spC (.spT (.lf 623721429 819801789) (.lf 688244335 919274603)) (.lf 696405335 926075437)) (.lf 943516906 1340067548))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B2a_sub_44_p0 c4_B2a_sub_44_p1)

theorem c4_B2a_sub_45 :
    evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1123574794 1728115850) (.lf 1229210031 1953791129)) (.spT (.lf 1174990345 1776400756) (.lf 1288212113 2007876370))) (.spC (.lf 1678281429 2998148177) (.lf 1678281429 2998148177))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_bot_s0_4 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2a_sub_47_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 17052546 17052546) (.lf 18344766 20740529)) (.spT (.lf 17006740 17006740) (.lf 18300044 20695807))) (.spT (.lf 16938684 16938684) (.lf 18237747 20615691))) (.lf 27774467 31428621)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16849143 16849143) (.lf 18156357 20523380)) (.spT (.lf 16760947 16760947) (.lf 18085847 20435242))) (.lf 27612044 31228876)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16674064 16674064) (.lf 18006323 20343920)) (.spT (.lf 16588467 16588467) (.lf 17927501 20247583))) (.lf 27525942 31194226)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16504126 16504126) (.lf 17866298 20165559)) (.spT (.lf 16421016 16421016) (.lf 17779230 20078491))) (.lf 27365129 30918854)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16339108 16339108) (.lf 17709974 19991015)) (.spT (.lf 16258377 16258377) (.lf 17649412 19913150))) (.lf 27191950 30807233)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16178798 16178798) (.lf 17570690 19820886)) (.spT (.lf 16100347 16100347) (.lf 17510721 19735217))) (.lf 27059436 30627527)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16023000 16023000) (.lf 17440451 19663949)) (.spT (.lf 15946734 15946734) (.lf 17372655 19579204))) (.lf 26988123 30530248)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15871527 15871527) (.lf 17313334 19509104)) (.spT (.lf 15797357 15797357) (.lf 17245901 19424813))) (.lf 26929905 30403524)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p8 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15724202 15724202) (.lf 17179592 19341260)) (.spT (.lf 15652043 15652043) (.lf 17112680 19274348))) (.lf 26831779 30281373)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p9 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15580859 15580859) (.lf 17053105 19202409)) (.spT (.lf 15510631 15510631) (.lf 16986686 19127687))) (.lf 26743869 30158223)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p10 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15441340 15441340) (.lf 16928528 19050146)) (.spT (.lf 15372967 15372967) (.lf 16870695 18984052))) (.lf 26613283 30035084)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p11 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15305494 15305494) (.lf 16810539 18914105)) (.spT (.lf 15238904 15238904) (.lf 16753276 18840482))) (.lf 26483715 29881009)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p12 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15173180 15173180) (.lf 16696589 18774605)) (.spT (.lf 14169663 15971404) (.lf 16639604 18701339))) (.lf 26439699 29780758)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p13 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14121306 15923296) (.lf 16582818 18643914)) (.spT (.lf 14073016 15859690) (.lf 16526110 18571005))) (.lf 26310851 29680224)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p14 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14024827 15681946) (.lf 16469521 18512645)) (.spT (.lf 13976773 15635214) (.lf 16413091 18456215))) (.lf 26182253 29527258)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_47_p15 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13933610 15569921) (.lf 16362405 18382210)) (.spT (.lf 13892789 15514245) (.lf 16314468 18318294))) (.lf 26163236 29464030)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_47 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 17052546 17052546) (.lf 18344766 20740529)) (.spT (.lf 17006740 17006740) (.lf 18300044 20695807))) (.spT (.lf 16938684 16938684) (.lf 18237747 20615691))) (.lf 27774467 31428621)) (.spT (.spC (.spT (.lf 16849143 16849143) (.lf 18156357 20523380)) (.spT (.lf 16760947 16760947) (.lf 18085847 20435242))) (.lf 27612044 31228876))) (.spC (.spT (.spC (.spT (.lf 16674064 16674064) (.lf 18006323 20343920)) (.spT (.lf 16588467 16588467) (.lf 17927501 20247583))) (.lf 27525942 31194226)) (.spT (.spC (.spT (.lf 16504126 16504126) (.lf 17866298 20165559)) (.spT (.lf 16421016 16421016) (.lf 17779230 20078491))) (.lf 27365129 30918854)))) (.spC (.spC (.spT (.spC (.spT (.lf 16339108 16339108) (.lf 17709974 19991015)) (.spT (.lf 16258377 16258377) (.lf 17649412 19913150))) (.lf 27191950 30807233)) (.spT (.spC (.spT (.lf 16178798 16178798) (.lf 17570690 19820886)) (.spT (.lf 16100347 16100347) (.lf 17510721 19735217))) (.lf 27059436 30627527))) (.spC (.spT (.spC (.spT (.lf 16023000 16023000) (.lf 17440451 19663949)) (.spT (.lf 15946734 15946734) (.lf 17372655 19579204))) (.lf 26988123 30530248)) (.spT (.spC (.spT (.lf 15871527 15871527) (.lf 17313334 19509104)) (.spT (.lf 15797357 15797357) (.lf 17245901 19424813))) (.lf 26929905 30403524))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15724202 15724202) (.lf 17179592 19341260)) (.spT (.lf 15652043 15652043) (.lf 17112680 19274348))) (.lf 26831779 30281373)) (.spT (.spC (.spT (.lf 15580859 15580859) (.lf 17053105 19202409)) (.spT (.lf 15510631 15510631) (.lf 16986686 19127687))) (.lf 26743869 30158223))) (.spC (.spT (.spC (.spT (.lf 15441340 15441340) (.lf 16928528 19050146)) (.spT (.lf 15372967 15372967) (.lf 16870695 18984052))) (.lf 26613283 30035084)) (.spT (.spC (.spT (.lf 15305494 15305494) (.lf 16810539 18914105)) (.spT (.lf 15238904 15238904) (.lf 16753276 18840482))) (.lf 26483715 29881009)))) (.spC (.spC (.spT (.spC (.spT (.lf 15173180 15173180) (.lf 16696589 18774605)) (.spT (.lf 14169663 15971404) (.lf 16639604 18701339))) (.lf 26439699 29780758)) (.spT (.spC (.spT (.lf 14121306 15923296) (.lf 16582818 18643914)) (.spT (.lf 14073016 15859690) (.lf 16526110 18571005))) (.lf 26310851 29680224))) (.spC (.spT (.spC (.spT (.lf 14024827 15681946) (.lf 16469521 18512645)) (.spT (.lf 13976773 15635214) (.lf 16413091 18456215))) (.lf 26182253 29527258)) (.spT (.spC (.spT (.lf 13933610 15569921) (.lf 16362405 18382210)) (.spT (.lf 13892789 15514245) (.lf 16314468 18318294))) (.lf 26163236 29464030)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩) (by decide +kernel) c4_B2a_sub_47_p0 c4_B2a_sub_47_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩) (by decide +kernel) c4_B2a_sub_47_p2 c4_B2a_sub_47_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩) (by decide +kernel) c4_B2a_sub_47_p4 c4_B2a_sub_47_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩) (by decide +kernel) c4_B2a_sub_47_p6 c4_B2a_sub_47_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩) (by decide +kernel) c4_B2a_sub_47_p8 c4_B2a_sub_47_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩) (by decide +kernel) c4_B2a_sub_47_p10 c4_B2a_sub_47_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩) (by decide +kernel) c4_B2a_sub_47_p12 c4_B2a_sub_47_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩) (by decide +kernel) c4_B2a_sub_47_p14 c4_B2a_sub_47_p15))))

private theorem c4_B2a_sub_48_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13790328 15463894) (.lf 16268774 18260090)) (.spT (.lf 13743331 15410059) (.lf 16213331 18196726))) (.spC (.lf 26069868 29350129) (.lf 26069868 29350129))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_48_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13696465 15360728) (.lf 16158041 18137891)) (.spT (.lf 13656377 15305800) (.lf 16110749 18074835))) (.spC (.lf 26025304 29281712) (.lf 26025304 29281712))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_48_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13558767 15201228) (.lf 16069650 18025971)) (.spT (.lf 13519122 15146838) (.lf 16022663 17963321))) (.spC (.lf 25964859 29167404) (.lf 25964859 29167404))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_48_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13471364 15093470) (.lf 15966062 17900004)) (.spT (.lf 13431975 15054991) (.lf 15919377 17853319))) (.spC (.lf 25904490 29114792) (.lf 25904490 29114792))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_48_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13402073 14955729) (.lf 15883939 17809874)) (.spT (.lf 13363038 14902357) (.lf 15837675 17748189))) (.spC (.lf 25884890 29082367) (.lf 25809055 28981254))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_48_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13317421 14849657) (.lf 15783610 17685775)) (.spT (.lf 13285019 14802794) (.lf 15745207 17632010))) (.spC (.lf 25783974 28948448) (.lf 25733615 28885498))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_48_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 13239712 14761867) (.lf 13239712 14761867)) (.lf 19350101 19350101)) (.spT (.lf 13085129 14715163) (.lf 19304980 19304980))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_48_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24682468 24682468) (.lf 25708588 28848231)) (.spT (.lf 24643037 24643037) (.lf 25670947 28798044))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_48_p8 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 13046868 14674865) (.lf 13046868 14674865)) (.lf 19260426 19260426)) (.spT (.spC (.lf 13008607 14622063) (.lf 13008607 14622063)) (.lf 19216430 19216430))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_48_p9 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24604158 24604158) (.lf 25633392 28763215)) (.spT (.lf 24565823 24565823) (.lf 25608384 28725703))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_48 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13790328 15463894) (.lf 16268774 18260090)) (.spT (.lf 13743331 15410059) (.lf 16213331 18196726))) (.spC (.lf 26069868 29350129) (.lf 26069868 29350129))) (.spT (.spC (.spT (.lf 13696465 15360728) (.lf 16158041 18137891)) (.spT (.lf 13656377 15305800) (.lf 16110749 18074835))) (.spC (.lf 26025304 29281712) (.lf 26025304 29281712)))) (.spC (.spT (.spC (.spT (.lf 13558767 15201228) (.lf 16069650 18025971)) (.spT (.lf 13519122 15146838) (.lf 16022663 17963321))) (.spC (.lf 25964859 29167404) (.lf 25964859 29167404))) (.spT (.spC (.spT (.lf 13471364 15093470) (.lf 15966062 17900004)) (.spT (.lf 13431975 15054991) (.lf 15919377 17853319))) (.spC (.lf 25904490 29114792) (.lf 25904490 29114792))))) (.spC (.spC (.spT (.spC (.spT (.lf 13402073 14955729) (.lf 15883939 17809874)) (.spT (.lf 13363038 14902357) (.lf 15837675 17748189))) (.spC (.lf 25884890 29082367) (.lf 25809055 28981254))) (.spT (.spC (.spT (.lf 13317421 14849657) (.lf 15783610 17685775)) (.spT (.lf 13285019 14802794) (.lf 15745207 17632010))) (.spC (.lf 25783974 28948448) (.lf 25733615 28885498)))) (.spC (.spT (.spC (.spT (.spC (.lf 13239712 14761867) (.lf 13239712 14761867)) (.lf 19350101 19350101)) (.spT (.lf 13085129 14715163) (.lf 19304980 19304980))) (.spC (.spT (.lf 24682468 24682468) (.lf 25708588 28848231)) (.spT (.lf 24643037 24643037) (.lf 25670947 28798044)))) (.spT (.spC (.spT (.spC (.lf 13046868 14674865) (.lf 13046868 14674865)) (.lf 19260426 19260426)) (.spT (.spC (.lf 13008607 14622063) (.lf 13008607 14622063)) (.lf 19216430 19216430))) (.spC (.spT (.lf 24604158 24604158) (.lf 25633392 28763215)) (.spT (.lf 24565823 24565823) (.lf 25608384 28725703))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩) (by decide +kernel) c4_B2a_sub_48_p0 c4_B2a_sub_48_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩) (by decide +kernel) c4_B2a_sub_48_p2 c4_B2a_sub_48_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) c4_B2a_sub_48_p4 c4_B2a_sub_48_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_48_p6 c4_B2a_sub_48_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_48_p8 c4_B2a_sub_48_p9))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 593383864 793210470) (.lf 654768401 887844966)) (.spT (.lf 609246601 806239490) (.lf 672272111 903403819))) (.spC (.lf 899402089 1293319194) (.lf 899402089 1293319194))) (.spT (.spC (.spT (.lf 623721429 819801789) (.lf 688244335 919274603)) (.lf 696405335 926075437)) (.lf 943516906 1340067548))) = true) ∧
    (evalC4Tree fn4_B2a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1123574794 1728115850) (.lf 1229210031 1953791129)) (.spT (.lf 1174990345 1776400756) (.lf 1288212113 2007876370))) (.spC (.lf 1678281429 2998148177) (.lf 1678281429 2998148177))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 32)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 17052546 17052546) (.lf 18344766 20740529)) (.spT (.lf 17006740 17006740) (.lf 18300044 20695807))) (.spT (.lf 16938684 16938684) (.lf 18237747 20615691))) (.lf 27774467 31428621)) (.spT (.spC (.spT (.lf 16849143 16849143) (.lf 18156357 20523380)) (.spT (.lf 16760947 16760947) (.lf 18085847 20435242))) (.lf 27612044 31228876))) (.spC (.spT (.spC (.spT (.lf 16674064 16674064) (.lf 18006323 20343920)) (.spT (.lf 16588467 16588467) (.lf 17927501 20247583))) (.lf 27525942 31194226)) (.spT (.spC (.spT (.lf 16504126 16504126) (.lf 17866298 20165559)) (.spT (.lf 16421016 16421016) (.lf 17779230 20078491))) (.lf 27365129 30918854)))) (.spC (.spC (.spT (.spC (.spT (.lf 16339108 16339108) (.lf 17709974 19991015)) (.spT (.lf 16258377 16258377) (.lf 17649412 19913150))) (.lf 27191950 30807233)) (.spT (.spC (.spT (.lf 16178798 16178798) (.lf 17570690 19820886)) (.spT (.lf 16100347 16100347) (.lf 17510721 19735217))) (.lf 27059436 30627527))) (.spC (.spT (.spC (.spT (.lf 16023000 16023000) (.lf 17440451 19663949)) (.spT (.lf 15946734 15946734) (.lf 17372655 19579204))) (.lf 26988123 30530248)) (.spT (.spC (.spT (.lf 15871527 15871527) (.lf 17313334 19509104)) (.spT (.lf 15797357 15797357) (.lf 17245901 19424813))) (.lf 26929905 30403524))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15724202 15724202) (.lf 17179592 19341260)) (.spT (.lf 15652043 15652043) (.lf 17112680 19274348))) (.lf 26831779 30281373)) (.spT (.spC (.spT (.lf 15580859 15580859) (.lf 17053105 19202409)) (.spT (.lf 15510631 15510631) (.lf 16986686 19127687))) (.lf 26743869 30158223))) (.spC (.spT (.spC (.spT (.lf 15441340 15441340) (.lf 16928528 19050146)) (.spT (.lf 15372967 15372967) (.lf 16870695 18984052))) (.lf 26613283 30035084)) (.spT (.spC (.spT (.lf 15305494 15305494) (.lf 16810539 18914105)) (.spT (.lf 15238904 15238904) (.lf 16753276 18840482))) (.lf 26483715 29881009)))) (.spC (.spC (.spT (.spC (.spT (.lf 15173180 15173180) (.lf 16696589 18774605)) (.spT (.lf 14169663 15971404) (.lf 16639604 18701339))) (.lf 26439699 29780758)) (.spT (.spC (.spT (.lf 14121306 15923296) (.lf 16582818 18643914)) (.spT (.lf 14073016 15859690) (.lf 16526110 18571005))) (.lf 26310851 29680224))) (.spC (.spT (.spC (.spT (.lf 14024827 15681946) (.lf 16469521 18512645)) (.spT (.lf 13976773 15635214) (.lf 16413091 18456215))) (.lf 26182253 29527258)) (.spT (.spC (.spT (.lf 13933610 15569921) (.lf 16362405 18382210)) (.spT (.lf 13892789 15514245) (.lf 16314468 18318294))) (.lf 26163236 29464030)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13790328 15463894) (.lf 16268774 18260090)) (.spT (.lf 13743331 15410059) (.lf 16213331 18196726))) (.spC (.lf 26069868 29350129) (.lf 26069868 29350129))) (.spT (.spC (.spT (.lf 13696465 15360728) (.lf 16158041 18137891)) (.spT (.lf 13656377 15305800) (.lf 16110749 18074835))) (.spC (.lf 26025304 29281712) (.lf 26025304 29281712)))) (.spC (.spT (.spC (.spT (.lf 13558767 15201228) (.lf 16069650 18025971)) (.spT (.lf 13519122 15146838) (.lf 16022663 17963321))) (.spC (.lf 25964859 29167404) (.lf 25964859 29167404))) (.spT (.spC (.spT (.lf 13471364 15093470) (.lf 15966062 17900004)) (.spT (.lf 13431975 15054991) (.lf 15919377 17853319))) (.spC (.lf 25904490 29114792) (.lf 25904490 29114792))))) (.spC (.spC (.spT (.spC (.spT (.lf 13402073 14955729) (.lf 15883939 17809874)) (.spT (.lf 13363038 14902357) (.lf 15837675 17748189))) (.spC (.lf 25884890 29082367) (.lf 25809055 28981254))) (.spT (.spC (.spT (.lf 13317421 14849657) (.lf 15783610 17685775)) (.spT (.lf 13285019 14802794) (.lf 15745207 17632010))) (.spC (.lf 25783974 28948448) (.lf 25733615 28885498)))) (.spC (.spT (.spC (.spT (.spC (.lf 13239712 14761867) (.lf 13239712 14761867)) (.lf 19350101 19350101)) (.spT (.lf 13085129 14715163) (.lf 19304980 19304980))) (.spC (.spT (.lf 24682468 24682468) (.lf 25708588 28848231)) (.spT (.lf 24643037 24643037) (.lf 25670947 28798044)))) (.spT (.spC (.spT (.spC (.lf 13046868 14674865) (.lf 13046868 14674865)) (.lf 19260426 19260426)) (.spT (.spC (.lf 13008607 14622063) (.lf 13008607 14622063)) (.lf 19216430 19216430))) (.spC (.spT (.lf 24604158 24604158) (.lf 25633392 28763215)) (.spT (.lf 24565823 24565823) (.lf 25608384 28725703))))))) = true) :=
  ⟨c4_B2a_sub_44, c4_B2a_sub_45, c4_B2a_bot_s0_4, c4_B2a_sub_47, c4_B2a_sub_48⟩
