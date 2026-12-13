-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P00_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:17:32.40313+00:00
-- url     : https://prove2.me/submissions/75a970ec-e0f7-4892-b42a-d5771ac87b27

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

private theorem c4_B2b_sub_18_p0 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10036715 12141765) (.lf 12119807 14698287)) (.spT (.lf 10007311 12107830) (.lf 12084300 14656862))) (.lf 20400617 24805304)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p1 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9986025 12081516) (.lf 12058596 14625127)) (.spT (.lf 9966521 12051156) (.lf 12035045 14589799))) (.lf 20350860 24729530)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p2 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9945176 12025943) (.lf 12009269 14559148)) (.spT (.lf 9920943 11991148) (.lf 11980006 14518181))) (.lf 20312876 24648930)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p3 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9896767 11959085) (.lf 11950812 14479960)) (.spT (.lf 9784254 11928997) (.lf 11927471 14444948))) (.lf 20253482 24618372)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p4 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9760495 11896880) (.lf 11898508 14406722)) (.spT (.lf 9736643 11873936) (.lf 11869431 14377645))) (.lf 20184552 24538421)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p5 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9810214 11846019) (.lf 11846297 14344847)) (.spT (.lf 9689112 11726276) (.lf 11811489 14310040))) (.lf 20197878 24463450)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p6 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9676414 11748709) (.lf 11796009 14283008)) (.spT (.lf 9648257 11664374) (.lf 11761685 14237243))) (.lf 20191266 24446072)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p7 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9634099 11687056) (.lf 11744426 14210272)) (.spT (.lf 9610693 11613180) (.lf 11715892 14176032))) (.lf 20079876 24371387)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p8 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9591301 11609972) (.lf 11692253 14144816)) (.spT (.lf 9567851 11581865) (.lf 11663665 14110511))) (.lf 20073266 24299641)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p9 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9549861 11531619) (.lf 11641736 14078249)) (.spT (.lf 9531246 11508216) (.lf 11619042 14049882))) (.lf 20024307 24225356)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p10 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9490037 11464401) (.lf 11596418 14023766)) (.spT (.lf 9471520 11435454) (.lf 11573791 13989826))) (.lf 19965818 24202858)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p11 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9425869 11391640) (.lf 11545562 13962332)) (.spT (.lf 9407441 11362808) (.lf 11522990 13928474))) (.lf 19917121 24144211)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p12 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9389196 11338400) (.lf 11500642 13899089)) (.spT (.lf 9370822 11309651) (.lf 11478136 13865330))) (.lf 19859043 24068158)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p13 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9347978 11283047) (.lf 11450154 13832495)) (.spT (.lf 9329648 11265594) (.lf 11427703 13810044))) (.lf 19810630 24070997)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p14 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9311860 11235261) (.lf 11405914 13774859)) (.spT (.lf 9293778 11212508) (.lf 11383767 13747175))) (.lf 19874559 23994816)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_18_p15 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9257928 11169811) (.lf 11367048 13722957)) (.spT (.lf 9217776 11119475) (.lf 11344955 13689816))) (.lf 19826084 23929033)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_18 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10036715 12141765) (.lf 12119807 14698287)) (.spT (.lf 10007311 12107830) (.lf 12084300 14656862))) (.lf 20400617 24805304)) (.spT (.spC (.spT (.lf 9986025 12081516) (.lf 12058596 14625127)) (.spT (.lf 9966521 12051156) (.lf 12035045 14589799))) (.lf 20350860 24729530))) (.spC (.spT (.spC (.spT (.lf 9945176 12025943) (.lf 12009269 14559148)) (.spT (.lf 9920943 11991148) (.lf 11980006 14518181))) (.lf 20312876 24648930)) (.spT (.spC (.spT (.lf 9896767 11959085) (.lf 11950812 14479960)) (.spT (.lf 9784254 11928997) (.lf 11927471 14444948))) (.lf 20253482 24618372)))) (.spC (.spC (.spT (.spC (.spT (.lf 9760495 11896880) (.lf 11898508 14406722)) (.spT (.lf 9736643 11873936) (.lf 11869431 14377645))) (.lf 20184552 24538421)) (.spT (.spC (.spT (.lf 9810214 11846019) (.lf 11846297 14344847)) (.spT (.lf 9689112 11726276) (.lf 11811489 14310040))) (.lf 20197878 24463450))) (.spC (.spT (.spC (.spT (.lf 9676414 11748709) (.lf 11796009 14283008)) (.spT (.lf 9648257 11664374) (.lf 11761685 14237243))) (.lf 20191266 24446072)) (.spT (.spC (.spT (.lf 9634099 11687056) (.lf 11744426 14210272)) (.spT (.lf 9610693 11613180) (.lf 11715892 14176032))) (.lf 20079876 24371387))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9591301 11609972) (.lf 11692253 14144816)) (.spT (.lf 9567851 11581865) (.lf 11663665 14110511))) (.lf 20073266 24299641)) (.spT (.spC (.spT (.lf 9549861 11531619) (.lf 11641736 14078249)) (.spT (.lf 9531246 11508216) (.lf 11619042 14049882))) (.lf 20024307 24225356))) (.spC (.spT (.spC (.spT (.lf 9490037 11464401) (.lf 11596418 14023766)) (.spT (.lf 9471520 11435454) (.lf 11573791 13989826))) (.lf 19965818 24202858)) (.spT (.spC (.spT (.lf 9425869 11391640) (.lf 11545562 13962332)) (.spT (.lf 9407441 11362808) (.lf 11522990 13928474))) (.lf 19917121 24144211)))) (.spC (.spC (.spT (.spC (.spT (.lf 9389196 11338400) (.lf 11500642 13899089)) (.spT (.lf 9370822 11309651) (.lf 11478136 13865330))) (.lf 19859043 24068158)) (.spT (.spC (.spT (.lf 9347978 11283047) (.lf 11450154 13832495)) (.spT (.lf 9329648 11265594) (.lf 11427703 13810044))) (.lf 19810630 24070997))) (.spC (.spT (.spC (.spT (.lf 9311860 11235261) (.lf 11405914 13774859)) (.spT (.lf 9293778 11212508) (.lf 11383767 13747175))) (.lf 19874559 23994816)) (.spT (.spC (.spT (.lf 9257928 11169811) (.lf 11367048 13722957)) (.spT (.lf 9217776 11119475) (.lf 11344955 13689816))) (.lf 19826084 23929033)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) c4_B2b_sub_18_p0 c4_B2b_sub_18_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) c4_B2b_sub_18_p2 c4_B2b_sub_18_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) c4_B2b_sub_18_p4 c4_B2b_sub_18_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) c4_B2b_sub_18_p6 c4_B2b_sub_18_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) c4_B2b_sub_18_p8 c4_B2b_sub_18_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) c4_B2b_sub_18_p10 c4_B2b_sub_18_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) c4_B2b_sub_18_p12 c4_B2b_sub_18_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) c4_B2b_sub_18_p14 c4_B2b_sub_18_p15))))

private theorem c4_B2b_sub_19_p0 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 36206512 44990283) (.lf 36206512 44990283)) (.spC (.lf 35645171 44218439) (.lf 35645171 44218439))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_19_p1 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35232936 43599749) (.lf 35232936 43599749)) (.spC (.lf 34822455 43018234) (.spC (.lf 34720436 42882209) (.lf 34720436 42882209)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_19_p2 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 34551841 42614052) (.lf 34551841 42614052)) (.spC (.lf 34366622 42361480) (.lf 34366622 42361480))) (.spC (.spC (.lf 34216387 42144350) (.lf 34216387 42144350)) (.spC (.lf 34082989 41944254) (.lf 34082989 41944254)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_19_p3 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 33917013 41711835) (.lf 33917013 41711835)) (.spC (.lf 33817744 41546386) (.lf 33817744 41546386))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_19_p4 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 33685900 41348620) (.lf 33653004 41299275)) (.spC (.spT (.lf 32961044 32961044) (.lf 33587379 41217243)) (.spT (.lf 32887268 32887268) (.lf 33538203 41118890)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_19_p5 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32815422 32815422) (.lf 33476115 41047013)) (.spT (.lf 32745442 32745442) (.lf 33427102 40965324))) (.spC (.spT (.lf 32677271 32677271) (.lf 33378033 40883604)) (.spT (.lf 32610850 32610850) (.lf 33329187 40818476)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_19_p6 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32546125 32546125) (.lf 33280626 40753569)) (.spT (.lf 32483043 32483043) (.lf 33248157 40672397))) (.spC (.spT (.lf 32421555 32421555) (.lf 33199486 40607554)) (.spT (.lf 32361611 32361611) (.lf 33150877 40526540)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_19_p7 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32303165 32303165) (.lf 33102534 40478085)) (.spT (.lf 32246173 32246173) (.lf 33070224 40413463))) (.spC (.spT (.lf 32190592 32190592) (.lf 33021797 40348888)) (.spT (.lf 32136380 32136380) (.lf 32989564 40284424)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_19_p8 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32083498 32083498) (.lf 32941373 40220101)) (.spT (.lf 32031908 32031908) (.lf 32925296 40171870))) (.spC (.spT (.lf 31981572 31981572) (.lf 32877097 40107626)) (.spT (.lf 31932455 31932455) (.lf 32845006 40059490)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_19_p9 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31884524 31884524) (.lf 32797205 39995545)) (.spT (.lf 31837744 31837744) (.lf 32781191 39947502))) (.spC (.spT (.lf 31792085 31792085) (.lf 32749256 39899615)) (.spT (.lf 31747517 31747517) (.lf 32717290 39851666)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_19_p10 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31704008 31704008) (.lf 32685386 39803873)) (.spT (.lf 31661532 31661532) (.lf 32669435 39756017))) (.spC (.spT (.lf 31620060 31620060) (.lf 32621610 39692303)) (.spT (.lf 31579565 31579565) (.lf 32605689 39660462)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_19_p11 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31540024 31540024) (.lf 32573637 39612458)) (.spT (.lf 31501409 31501409) (.lf 32541843 39564766))) (.spC (.spT (.lf 31463699 31463699) (.lf 32510071 39517097)) (.spT (.lf 31426869 31426869) (.lf 32494197 39485349)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_19_p12 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 31390897 31390897) (.lf 32462542 39437850)) (.spT (.lf 31355761 31355761) (.lf 32446699 39406164))) (.spC (.spT (.lf 31321441 31321441) (.lf 32415013 39358619)) (.spT (.lf 31287917 31287917) (.lf 32399185 39326964)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_19 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36206512 44990283) (.lf 36206512 44990283)) (.spC (.lf 35645171 44218439) (.lf 35645171 44218439))) (.spC (.spC (.lf 35232936 43599749) (.lf 35232936 43599749)) (.spC (.lf 34822455 43018234) (.spC (.lf 34720436 42882209) (.lf 34720436 42882209))))) (.spC (.spC (.spC (.spC (.lf 34551841 42614052) (.lf 34551841 42614052)) (.spC (.lf 34366622 42361480) (.lf 34366622 42361480))) (.spC (.spC (.lf 34216387 42144350) (.lf 34216387 42144350)) (.spC (.lf 34082989 41944254) (.lf 34082989 41944254)))) (.spC (.spC (.spC (.lf 33917013 41711835) (.lf 33917013 41711835)) (.spC (.lf 33817744 41546386) (.lf 33817744 41546386))) (.spC (.spC (.lf 33685900 41348620) (.lf 33653004 41299275)) (.spC (.spT (.lf 32961044 32961044) (.lf 33587379 41217243)) (.spT (.lf 32887268 32887268) (.lf 33538203 41118890))))))) (.spC (.spC (.spC (.spC (.spC (.spT (.lf 32815422 32815422) (.lf 33476115 41047013)) (.spT (.lf 32745442 32745442) (.lf 33427102 40965324))) (.spC (.spT (.lf 32677271 32677271) (.lf 33378033 40883604)) (.spT (.lf 32610850 32610850) (.lf 33329187 40818476)))) (.spC (.spC (.spT (.lf 32546125 32546125) (.lf 33280626 40753569)) (.spT (.lf 32483043 32483043) (.lf 33248157 40672397))) (.spC (.spT (.lf 32421555 32421555) (.lf 33199486 40607554)) (.spT (.lf 32361611 32361611) (.lf 33150877 40526540))))) (.spC (.spC (.spC (.spT (.lf 32303165 32303165) (.lf 33102534 40478085)) (.spT (.lf 32246173 32246173) (.lf 33070224 40413463))) (.spC (.spT (.lf 32190592 32190592) (.lf 33021797 40348888)) (.spT (.lf 32136380 32136380) (.lf 32989564 40284424)))) (.spC (.spC (.spT (.lf 32083498 32083498) (.lf 32941373 40220101)) (.spT (.lf 32031908 32031908) (.lf 32925296 40171870))) (.spC (.spT (.lf 31981572 31981572) (.lf 32877097 40107626)) (.spT (.lf 31932455 31932455) (.lf 32845006 40059490)))))) (.spC (.spC (.spC (.spC (.spT (.lf 31884524 31884524) (.lf 32797205 39995545)) (.spT (.lf 31837744 31837744) (.lf 32781191 39947502))) (.spC (.spT (.lf 31792085 31792085) (.lf 32749256 39899615)) (.spT (.lf 31747517 31747517) (.lf 32717290 39851666)))) (.spC (.spC (.spT (.lf 31704008 31704008) (.lf 32685386 39803873)) (.spT (.lf 31661532 31661532) (.lf 32669435 39756017))) (.spC (.spT (.lf 31620060 31620060) (.lf 32621610 39692303)) (.spT (.lf 31579565 31579565) (.lf 32605689 39660462))))) (.spC (.spC (.spC (.spT (.lf 31540024 31540024) (.lf 32573637 39612458)) (.spT (.lf 31501409 31501409) (.lf 32541843 39564766))) (.spC (.spT (.lf 31463699 31463699) (.lf 32510071 39517097)) (.spT (.lf 31426869 31426869) (.lf 32494197 39485349)))) (.spC (.spC (.spT (.lf 31390897 31390897) (.lf 32462542 39437850)) (.spT (.lf 31355761 31355761) (.lf 32446699 39406164))) (.spC (.spT (.lf 31321441 31321441) (.lf 32415013 39358619)) (.spT (.lf 31287917 31287917) (.lf 32399185 39326964)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B2b_sub_19_p0 c4_B2b_sub_19_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B2b_sub_19_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B2b_sub_19_p3 c4_B2b_sub_19_p4))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) c4_B2b_sub_19_p5 c4_B2b_sub_19_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B2b_sub_19_p7 c4_B2b_sub_19_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) c4_B2b_sub_19_p9 c4_B2b_sub_19_p10) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) c4_B2b_sub_19_p11 c4_B2b_sub_19_p12))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10036715 12141765) (.lf 12119807 14698287)) (.spT (.lf 10007311 12107830) (.lf 12084300 14656862))) (.lf 20400617 24805304)) (.spT (.spC (.spT (.lf 9986025 12081516) (.lf 12058596 14625127)) (.spT (.lf 9966521 12051156) (.lf 12035045 14589799))) (.lf 20350860 24729530))) (.spC (.spT (.spC (.spT (.lf 9945176 12025943) (.lf 12009269 14559148)) (.spT (.lf 9920943 11991148) (.lf 11980006 14518181))) (.lf 20312876 24648930)) (.spT (.spC (.spT (.lf 9896767 11959085) (.lf 11950812 14479960)) (.spT (.lf 9784254 11928997) (.lf 11927471 14444948))) (.lf 20253482 24618372)))) (.spC (.spC (.spT (.spC (.spT (.lf 9760495 11896880) (.lf 11898508 14406722)) (.spT (.lf 9736643 11873936) (.lf 11869431 14377645))) (.lf 20184552 24538421)) (.spT (.spC (.spT (.lf 9810214 11846019) (.lf 11846297 14344847)) (.spT (.lf 9689112 11726276) (.lf 11811489 14310040))) (.lf 20197878 24463450))) (.spC (.spT (.spC (.spT (.lf 9676414 11748709) (.lf 11796009 14283008)) (.spT (.lf 9648257 11664374) (.lf 11761685 14237243))) (.lf 20191266 24446072)) (.spT (.spC (.spT (.lf 9634099 11687056) (.lf 11744426 14210272)) (.spT (.lf 9610693 11613180) (.lf 11715892 14176032))) (.lf 20079876 24371387))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9591301 11609972) (.lf 11692253 14144816)) (.spT (.lf 9567851 11581865) (.lf 11663665 14110511))) (.lf 20073266 24299641)) (.spT (.spC (.spT (.lf 9549861 11531619) (.lf 11641736 14078249)) (.spT (.lf 9531246 11508216) (.lf 11619042 14049882))) (.lf 20024307 24225356))) (.spC (.spT (.spC (.spT (.lf 9490037 11464401) (.lf 11596418 14023766)) (.spT (.lf 9471520 11435454) (.lf 11573791 13989826))) (.lf 19965818 24202858)) (.spT (.spC (.spT (.lf 9425869 11391640) (.lf 11545562 13962332)) (.spT (.lf 9407441 11362808) (.lf 11522990 13928474))) (.lf 19917121 24144211)))) (.spC (.spC (.spT (.spC (.spT (.lf 9389196 11338400) (.lf 11500642 13899089)) (.spT (.lf 9370822 11309651) (.lf 11478136 13865330))) (.lf 19859043 24068158)) (.spT (.spC (.spT (.lf 9347978 11283047) (.lf 11450154 13832495)) (.spT (.lf 9329648 11265594) (.lf 11427703 13810044))) (.lf 19810630 24070997))) (.spC (.spT (.spC (.spT (.lf 9311860 11235261) (.lf 11405914 13774859)) (.spT (.lf 9293778 11212508) (.lf 11383767 13747175))) (.lf 19874559 23994816)) (.spT (.spC (.spT (.lf 9257928 11169811) (.lf 11367048 13722957)) (.spT (.lf 9217776 11119475) (.lf 11344955 13689816))) (.lf 19826084 23929033)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36206512 44990283) (.lf 36206512 44990283)) (.spC (.lf 35645171 44218439) (.lf 35645171 44218439))) (.spC (.spC (.lf 35232936 43599749) (.lf 35232936 43599749)) (.spC (.lf 34822455 43018234) (.spC (.lf 34720436 42882209) (.lf 34720436 42882209))))) (.spC (.spC (.spC (.spC (.lf 34551841 42614052) (.lf 34551841 42614052)) (.spC (.lf 34366622 42361480) (.lf 34366622 42361480))) (.spC (.spC (.lf 34216387 42144350) (.lf 34216387 42144350)) (.spC (.lf 34082989 41944254) (.lf 34082989 41944254)))) (.spC (.spC (.spC (.lf 33917013 41711835) (.lf 33917013 41711835)) (.spC (.lf 33817744 41546386) (.lf 33817744 41546386))) (.spC (.spC (.lf 33685900 41348620) (.lf 33653004 41299275)) (.spC (.spT (.lf 32961044 32961044) (.lf 33587379 41217243)) (.spT (.lf 32887268 32887268) (.lf 33538203 41118890))))))) (.spC (.spC (.spC (.spC (.spC (.spT (.lf 32815422 32815422) (.lf 33476115 41047013)) (.spT (.lf 32745442 32745442) (.lf 33427102 40965324))) (.spC (.spT (.lf 32677271 32677271) (.lf 33378033 40883604)) (.spT (.lf 32610850 32610850) (.lf 33329187 40818476)))) (.spC (.spC (.spT (.lf 32546125 32546125) (.lf 33280626 40753569)) (.spT (.lf 32483043 32483043) (.lf 33248157 40672397))) (.spC (.spT (.lf 32421555 32421555) (.lf 33199486 40607554)) (.spT (.lf 32361611 32361611) (.lf 33150877 40526540))))) (.spC (.spC (.spC (.spT (.lf 32303165 32303165) (.lf 33102534 40478085)) (.spT (.lf 32246173 32246173) (.lf 33070224 40413463))) (.spC (.spT (.lf 32190592 32190592) (.lf 33021797 40348888)) (.spT (.lf 32136380 32136380) (.lf 32989564 40284424)))) (.spC (.spC (.spT (.lf 32083498 32083498) (.lf 32941373 40220101)) (.spT (.lf 32031908 32031908) (.lf 32925296 40171870))) (.spC (.spT (.lf 31981572 31981572) (.lf 32877097 40107626)) (.spT (.lf 31932455 31932455) (.lf 32845006 40059490)))))) (.spC (.spC (.spC (.spC (.spT (.lf 31884524 31884524) (.lf 32797205 39995545)) (.spT (.lf 31837744 31837744) (.lf 32781191 39947502))) (.spC (.spT (.lf 31792085 31792085) (.lf 32749256 39899615)) (.spT (.lf 31747517 31747517) (.lf 32717290 39851666)))) (.spC (.spC (.spT (.lf 31704008 31704008) (.lf 32685386 39803873)) (.spT (.lf 31661532 31661532) (.lf 32669435 39756017))) (.spC (.spT (.lf 31620060 31620060) (.lf 32621610 39692303)) (.spT (.lf 31579565 31579565) (.lf 32605689 39660462))))) (.spC (.spC (.spC (.spT (.lf 31540024 31540024) (.lf 32573637 39612458)) (.spT (.lf 31501409 31501409) (.lf 32541843 39564766))) (.spC (.spT (.lf 31463699 31463699) (.lf 32510071 39517097)) (.spT (.lf 31426869 31426869) (.lf 32494197 39485349)))) (.spC (.spC (.spT (.lf 31390897 31390897) (.lf 32462542 39437850)) (.spT (.lf 31355761 31355761) (.lf 32446699 39406164))) (.spC (.spT (.lf 31321441 31321441) (.lf 32415013 39358619)) (.spT (.lf 31287917 31287917) (.lf 32399185 39326964)))))))) = true) :=
  ⟨c4_B2b_sub_18, c4_B2b_sub_19⟩
