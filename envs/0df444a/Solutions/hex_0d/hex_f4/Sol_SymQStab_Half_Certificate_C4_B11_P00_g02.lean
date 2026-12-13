-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:22:46.395414+00:00
-- url     : https://prove2.me/submissions/1fd0d8b4-5d7b-445f-ab7c-5e29aa1983f8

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_15_p0 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 8916311 19763696) (.lf 12013556 26521322)) (.spT (.lf 8890240 19572783) (.lf 11978429 26404231))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_15_p1 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 8864169 19493226) (.lf 11943302 26304640)) (.spT (.spC (.lf 8838225 19408294) (.lf 8838225 19408294)) (.lf 11908346 26199772))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_15_p2 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 8812574 19329853) (.spT (.lf 7269406 15917831) (.lf 8778150 19278217))) (.lf 11873784 26101620)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_15_p3 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7190299 15809262) (.lf 8765317 19233214)) (.spT (.lf 7172684 15766115) (.lf 8743844 19181679))) (.lf 11850616 26008947)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_15_p4 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7159853 15723792) (.lf 8728201 19133246)) (.spT (.lf 7149426 15682150) (.lf 8715490 19086639))) (.lf 11815976 25905039)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_15_p5 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7132007 15641128) (.lf 8694256 19037322)) (.spT (.lf 7121600 15599568) (.lf 8681570 18990806))) (.lf 11792921 25812817)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_15_p6 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7103913 15562045) (.lf 8660008 18944861)) (.spT (.lf 7090079 15518039) (.lf 8643143 18894267))) (.lf 11757905 25725534)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_15_p7 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7079696 15478206) (.lf 8630487 18849490)) (.spT (.lf 7062437 15377084) (.lf 8609447 18807411))) (.lf 11734962 25633765)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_15_p8 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7055527 15331299) (.lf 8601023 18758269)) (.spT (.lf 7041760 15296030) (.lf 8584240 18716313))) (.lf 11700605 25547855)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_15_p9 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7028020 15258211) (.lf 8567491 18671820)) (.spT (.lf 6987716 15211298) (.lf 8559116 18621571))) (.lf 11677774 25456533)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_15_p10 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7004108 15176063) (.lf 8538341 18578058)) (.spT (.lf 6990401 15140948) (.lf 8521632 18536285))) (.lf 11649430 25371367)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_15_p11 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6976768 15109054) (.lf 8505013 18497770)) (.spT (.lf 6929931 15032512) (.lf 8488336 18447741))) (.lf 11626710 25286168)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_15_p12 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6913030 15005769) (.lf 8467635 18412669)) (.spT (.lf 6906239 14959208) (.lf 8459317 18362762))) (.lf 11598355 25201147)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_15_p13 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6892764 14926656) (.lf 8442811 18323568)) (.spT (.lf 6862751 14875370) (.lf 8426208 18282059))) (.lf 11575724 25121939)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_15 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 8916311 19763696) (.lf 12013556 26521322)) (.spT (.lf 8890240 19572783) (.lf 11978429 26404231))) (.spC (.spT (.lf 8864169 19493226) (.lf 11943302 26304640)) (.spT (.spC (.lf 8838225 19408294) (.lf 8838225 19408294)) (.lf 11908346 26199772)))) (.spC (.spC (.spT (.spC (.lf 8812574 19329853) (.spT (.lf 7269406 15917831) (.lf 8778150 19278217))) (.lf 11873784 26101620)) (.spT (.spC (.spT (.lf 7190299 15809262) (.lf 8765317 19233214)) (.spT (.lf 7172684 15766115) (.lf 8743844 19181679))) (.lf 11850616 26008947))) (.spC (.spT (.spC (.spT (.lf 7159853 15723792) (.lf 8728201 19133246)) (.spT (.lf 7149426 15682150) (.lf 8715490 19086639))) (.lf 11815976 25905039)) (.spT (.spC (.spT (.lf 7132007 15641128) (.lf 8694256 19037322)) (.spT (.lf 7121600 15599568) (.lf 8681570 18990806))) (.lf 11792921 25812817))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7103913 15562045) (.lf 8660008 18944861)) (.spT (.lf 7090079 15518039) (.lf 8643143 18894267))) (.lf 11757905 25725534)) (.spT (.spC (.spT (.lf 7079696 15478206) (.lf 8630487 18849490)) (.spT (.lf 7062437 15377084) (.lf 8609447 18807411))) (.lf 11734962 25633765))) (.spC (.spT (.spC (.spT (.lf 7055527 15331299) (.lf 8601023 18758269)) (.spT (.lf 7041760 15296030) (.lf 8584240 18716313))) (.lf 11700605 25547855)) (.spT (.spC (.spT (.lf 7028020 15258211) (.lf 8567491 18671820)) (.spT (.lf 6987716 15211298) (.lf 8559116 18621571))) (.lf 11677774 25456533)))) (.spC (.spC (.spT (.spC (.spT (.lf 7004108 15176063) (.lf 8538341 18578058)) (.spT (.lf 6990401 15140948) (.lf 8521632 18536285))) (.lf 11649430 25371367)) (.spT (.spC (.spT (.lf 6976768 15109054) (.lf 8505013 18497770)) (.spT (.lf 6929931 15032512) (.lf 8488336 18447741))) (.lf 11626710 25286168))) (.spC (.spT (.spC (.spT (.lf 6913030 15005769) (.lf 8467635 18412669)) (.spT (.lf 6906239 14959208) (.lf 8459317 18362762))) (.lf 11598355 25201147)) (.spT (.spC (.spT (.lf 6892764 14926656) (.lf 8442811 18323568)) (.spT (.lf 6862751 14875370) (.lf 8426208 18282059))) (.lf 11575724 25121939)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) c4_B11_sub_15_p0 c4_B11_sub_15_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) c4_B11_sub_15_p2 c4_B11_sub_15_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) c4_B11_sub_15_p4 c4_B11_sub_15_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) c4_B11_sub_15_p6 c4_B11_sub_15_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) c4_B11_sub_15_p8 c4_B11_sub_15_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) c4_B11_sub_15_p10 c4_B11_sub_15_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) c4_B11_sub_15_p12 c4_B11_sub_15_p13))))

private theorem c4_B11_sub_16_p0 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 25969411 61340166) (.lf 25969411 61340166)) (.spC (.lf 25367803 59134270) (.lf 25367803 59134270))) (.spC (.spC (.lf 25026662 57520666) (.lf 25026662 57520666)) (.spC (.lf 24735654 56162630) (.lf 24735654 56162630)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_16_p1 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 24453902 55032632) (.lf 24453902 55032632)) (.spC (.lf 24311175 54128694) (.lf 24311175 54128694))) (.spC (.spC (.lf 24216394 53347120) (.lf 24216394 53347120)) (.spC (.lf 24145586 52709846) (.lf 24145586 52709846)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_16 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 25969411 61340166) (.lf 25969411 61340166)) (.spC (.lf 25367803 59134270) (.lf 25367803 59134270))) (.spC (.spC (.lf 25026662 57520666) (.lf 25026662 57520666)) (.spC (.lf 24735654 56162630) (.lf 24735654 56162630)))) (.spC (.spC (.spC (.lf 24453902 55032632) (.lf 24453902 55032632)) (.spC (.lf 24311175 54128694) (.lf 24311175 54128694))) (.spC (.spC (.lf 24216394 53347120) (.lf 24216394 53347120)) (.spC (.lf 24145586 52709846) (.lf 24145586 52709846))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B11_sub_16_p0 c4_B11_sub_16_p1)

private theorem c4_B11_sub_17_p0 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 42853284 101613038) (.lf 42853284 101613038)) (.spC (.lf 42603168 99612106) (.lf 42603168 99612106))) (.spC (.spC (.lf 42478839 97994946) (.lf 42478839 97994946)) (.spC (.lf 42437397 96751663) (.lf 42437397 96751663)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_17_p1 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 42437073 95721979) (.lf 42437073 95721979)) (.spC (.lf 42561644 94933031) (.lf 42561644 94933031))) (.spC (.spC (.lf 42665555 94288218) (.lf 42665555 94288218)) (.lf 42728145 94016994))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_17 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 42853284 101613038) (.lf 42853284 101613038)) (.spC (.lf 42603168 99612106) (.lf 42603168 99612106))) (.spC (.spC (.lf 42478839 97994946) (.lf 42478839 97994946)) (.spC (.lf 42437397 96751663) (.lf 42437397 96751663)))) (.spC (.spC (.spC (.lf 42437073 95721979) (.lf 42437073 95721979)) (.spC (.lf 42561644 94933031) (.lf 42561644 94933031))) (.spC (.spC (.lf 42665555 94288218) (.lf 42665555 94288218)) (.lf 42728145 94016994)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B11_sub_17_p0 c4_B11_sub_17_p1)

private theorem c4_B11_sub_18_p0 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 76632387 182705071) (.lf 76632387 182705071)) (.lf 76782353 181580329)) (.spC (.lf 77535121 178870364) (.lf 77535121 178870364))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_18_p1 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 78600601 177262772) (.lf 78600601 177262772)) (.spC (.lf 79681552 176413453) (.lf 79681552 176413453))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_18 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 76632387 182705071) (.lf 76632387 182705071)) (.lf 76782353 181580329)) (.spC (.lf 77535121 178870364) (.lf 77535121 178870364))) (.spC (.spC (.lf 78600601 177262772) (.lf 78600601 177262772)) (.spC (.lf 79681552 176413453) (.lf 79681552 176413453)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B11_sub_18_p0 c4_B11_sub_18_p1)

theorem c4_B11_sub_19 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 144252012 345939949) (.lf 144252012 345939949)) (.spC (.lf 147097219 343663783) (.lf 147097219 343663783))) (.spC (.spC (.lf 150147032 342929810) (.lf 150147032 342929810)) (.spC (.lf 152957666 342781882) (.lf 152957666 342781882)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_20 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.lf 280590882 679445055) (.lf 280590882 679445055)) (.spC (.lf 294059244 680567418) (.lf 294059244 680567418))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_21 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 456359100 1140385748) (.lf 540870044 1368565298)) (.spT (.lf 479222782 1139945411) (.lf 567967741 1372900930))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_22 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 894415780 2303626499) (.lf 1050323118 2763142863)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B11_sub_24_p0 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12975192 28147026) (.lf 16124511 34949554)) (.spT (.lf 12874218 27886257) (.lf 15999028 34635847))) (.spC (.spT (.lf 12798119 27519198) (.lf 15904458 34353145)) (.spT (.lf 12711057 27272019) (.lf 15796264 34059477)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_24_p1 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12515406 26973850) (.lf 15705608 33783703)) (.spT (.lf 12442217 26692453) (.lf 15613762 33523474))) (.spC (.spT (.lf 12381652 26482209) (.lf 15537759 33279979)) (.spT (.lf 12309315 26144047) (.lf 15446983 33022781)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_24_p2 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12238777 25930875) (.lf 15358465 32770191)) (.spT (.lf 11940327 25620263) (.lf 15283618 32545653))) (.spC (.spT (.lf 12001176 25431222) (.lf 15209411 32322987)) (.spT (.lf 11931062 25234533) (.lf 15120554 32086034)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_24_p3 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11754853 24943291) (.lf 15046212 31878654)) (.spT (.lf 11709025 24765020) (.lf 14987552 31673345))) (.spC (.spT (.lf 11652074 24580128) (.lf 14914655 31454852)) (.spT (.lf 11595345 24424805) (.lf 14842042 31266059)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_24_p4 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11486077 24139666) (.lf 14776059 31065943)) (.spT (.lf 11383803 23979448) (.lf 14718452 30878722))) (.spC (.spT (.lf 11328401 23826741) (.lf 14646822 30692439)) (.spT (.lf 11284236 23553942) (.lf 14589719 30506855)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_24_p5 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11240240 23410621) (.lf 14532835 30336426)) (.spT (.lf 11083323 23267648) (.lf 14476177 30166451))) (.spC (.spT (.lf 11152767 23125231) (.lf 14419739 29997138)) (.spT (.lf 10997072 22871155) (.lf 14363522 29828486)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_24_p6 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10954174 22744757) (.lf 14307493 29674948)) (.spT (.lf 10911468 22604436) (.lf 14251713 29507609))) (.spC (.spT (.lf 10879625 22430356) (.lf 14210123 29368893)) (.spT (.lf 10737091 22242819) (.lf 14168532 29216394)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_24_p7 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10695474 22132879) (.lf 14113615 29079423)) (.spT (.lf 10664200 22015631) (.lf 14072347 28941864))) (.spC (.spT (.lf 10622564 21782034) (.lf 14017403 28790736)) (.spT (.lf 10591473 21665792) (.lf 13976377 28653981)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_24 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 12975192 28147026) (.lf 16124511 34949554)) (.spT (.lf 12874218 27886257) (.lf 15999028 34635847))) (.spC (.spT (.lf 12798119 27519198) (.lf 15904458 34353145)) (.spT (.lf 12711057 27272019) (.lf 15796264 34059477)))) (.spC (.spC (.spT (.lf 12515406 26973850) (.lf 15705608 33783703)) (.spT (.lf 12442217 26692453) (.lf 15613762 33523474))) (.spC (.spT (.lf 12381652 26482209) (.lf 15537759 33279979)) (.spT (.lf 12309315 26144047) (.lf 15446983 33022781))))) (.spC (.spC (.spC (.spT (.lf 12238777 25930875) (.lf 15358465 32770191)) (.spT (.lf 11940327 25620263) (.lf 15283618 32545653))) (.spC (.spT (.lf 12001176 25431222) (.lf 15209411 32322987)) (.spT (.lf 11931062 25234533) (.lf 15120554 32086034)))) (.spC (.spC (.spT (.lf 11754853 24943291) (.lf 15046212 31878654)) (.spT (.lf 11709025 24765020) (.lf 14987552 31673345))) (.spC (.spT (.lf 11652074 24580128) (.lf 14914655 31454852)) (.spT (.lf 11595345 24424805) (.lf 14842042 31266059)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11486077 24139666) (.lf 14776059 31065943)) (.spT (.lf 11383803 23979448) (.lf 14718452 30878722))) (.spC (.spT (.lf 11328401 23826741) (.lf 14646822 30692439)) (.spT (.lf 11284236 23553942) (.lf 14589719 30506855)))) (.spC (.spC (.spT (.lf 11240240 23410621) (.lf 14532835 30336426)) (.spT (.lf 11083323 23267648) (.lf 14476177 30166451))) (.spC (.spT (.lf 11152767 23125231) (.lf 14419739 29997138)) (.spT (.lf 10997072 22871155) (.lf 14363522 29828486))))) (.spC (.spC (.spC (.spT (.lf 10954174 22744757) (.lf 14307493 29674948)) (.spT (.lf 10911468 22604436) (.lf 14251713 29507609))) (.spC (.spT (.lf 10879625 22430356) (.lf 14210123 29368893)) (.spT (.lf 10737091 22242819) (.lf 14168532 29216394)))) (.spC (.spC (.spT (.lf 10695474 22132879) (.lf 14113615 29079423)) (.spT (.lf 10664200 22015631) (.lf 14072347 28941864))) (.spC (.spT (.lf 10622564 21782034) (.lf 14017403 28790736)) (.spT (.lf 10591473 21665792) (.lf 13976377 28653981))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B11_sub_24_p0 c4_B11_sub_24_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B11_sub_24_p2 c4_B11_sub_24_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B11_sub_24_p4 c4_B11_sub_24_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B11_sub_24_p6 c4_B11_sub_24_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 8916311 19763696) (.lf 12013556 26521322)) (.spT (.lf 8890240 19572783) (.lf 11978429 26404231))) (.spC (.spT (.lf 8864169 19493226) (.lf 11943302 26304640)) (.spT (.spC (.lf 8838225 19408294) (.lf 8838225 19408294)) (.lf 11908346 26199772)))) (.spC (.spC (.spT (.spC (.lf 8812574 19329853) (.spT (.lf 7269406 15917831) (.lf 8778150 19278217))) (.lf 11873784 26101620)) (.spT (.spC (.spT (.lf 7190299 15809262) (.lf 8765317 19233214)) (.spT (.lf 7172684 15766115) (.lf 8743844 19181679))) (.lf 11850616 26008947))) (.spC (.spT (.spC (.spT (.lf 7159853 15723792) (.lf 8728201 19133246)) (.spT (.lf 7149426 15682150) (.lf 8715490 19086639))) (.lf 11815976 25905039)) (.spT (.spC (.spT (.lf 7132007 15641128) (.lf 8694256 19037322)) (.spT (.lf 7121600 15599568) (.lf 8681570 18990806))) (.lf 11792921 25812817))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7103913 15562045) (.lf 8660008 18944861)) (.spT (.lf 7090079 15518039) (.lf 8643143 18894267))) (.lf 11757905 25725534)) (.spT (.spC (.spT (.lf 7079696 15478206) (.lf 8630487 18849490)) (.spT (.lf 7062437 15377084) (.lf 8609447 18807411))) (.lf 11734962 25633765))) (.spC (.spT (.spC (.spT (.lf 7055527 15331299) (.lf 8601023 18758269)) (.spT (.lf 7041760 15296030) (.lf 8584240 18716313))) (.lf 11700605 25547855)) (.spT (.spC (.spT (.lf 7028020 15258211) (.lf 8567491 18671820)) (.spT (.lf 6987716 15211298) (.lf 8559116 18621571))) (.lf 11677774 25456533)))) (.spC (.spC (.spT (.spC (.spT (.lf 7004108 15176063) (.lf 8538341 18578058)) (.spT (.lf 6990401 15140948) (.lf 8521632 18536285))) (.lf 11649430 25371367)) (.spT (.spC (.spT (.lf 6976768 15109054) (.lf 8505013 18497770)) (.spT (.lf 6929931 15032512) (.lf 8488336 18447741))) (.lf 11626710 25286168))) (.spC (.spT (.spC (.spT (.lf 6913030 15005769) (.lf 8467635 18412669)) (.spT (.lf 6906239 14959208) (.lf 8459317 18362762))) (.lf 11598355 25201147)) (.spT (.spC (.spT (.lf 6892764 14926656) (.lf 8442811 18323568)) (.spT (.lf 6862751 14875370) (.lf 8426208 18282059))) (.lf 11575724 25121939)))))) = true) ∧
    (evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 25969411 61340166) (.lf 25969411 61340166)) (.spC (.lf 25367803 59134270) (.lf 25367803 59134270))) (.spC (.spC (.lf 25026662 57520666) (.lf 25026662 57520666)) (.spC (.lf 24735654 56162630) (.lf 24735654 56162630)))) (.spC (.spC (.spC (.lf 24453902 55032632) (.lf 24453902 55032632)) (.spC (.lf 24311175 54128694) (.lf 24311175 54128694))) (.spC (.spC (.lf 24216394 53347120) (.lf 24216394 53347120)) (.spC (.lf 24145586 52709846) (.lf 24145586 52709846))))) = true) ∧
    (evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 42853284 101613038) (.lf 42853284 101613038)) (.spC (.lf 42603168 99612106) (.lf 42603168 99612106))) (.spC (.spC (.lf 42478839 97994946) (.lf 42478839 97994946)) (.spC (.lf 42437397 96751663) (.lf 42437397 96751663)))) (.spC (.spC (.spC (.lf 42437073 95721979) (.lf 42437073 95721979)) (.spC (.lf 42561644 94933031) (.lf 42561644 94933031))) (.spC (.spC (.lf 42665555 94288218) (.lf 42665555 94288218)) (.lf 42728145 94016994)))) = true) ∧
    (evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 76632387 182705071) (.lf 76632387 182705071)) (.lf 76782353 181580329)) (.spC (.lf 77535121 178870364) (.lf 77535121 178870364))) (.spC (.spC (.lf 78600601 177262772) (.lf 78600601 177262772)) (.spC (.lf 79681552 176413453) (.lf 79681552 176413453)))) = true) ∧
    (evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 144252012 345939949) (.lf 144252012 345939949)) (.spC (.lf 147097219 343663783) (.lf 147097219 343663783))) (.spC (.spC (.lf 150147032 342929810) (.lf 150147032 342929810)) (.spC (.lf 152957666 342781882) (.lf 152957666 342781882)))) = true) ∧
    (evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.lf 280590882 679445055) (.lf 280590882 679445055)) (.spC (.lf 294059244 680567418) (.lf 294059244 680567418))) = true) ∧
    (evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 456359100 1140385748) (.lf 540870044 1368565298)) (.spT (.lf 479222782 1139945411) (.lf 567967741 1372900930))) = true) ∧
    (evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 894415780 2303626499) (.lf 1050323118 2763142863)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 12975192 28147026) (.lf 16124511 34949554)) (.spT (.lf 12874218 27886257) (.lf 15999028 34635847))) (.spC (.spT (.lf 12798119 27519198) (.lf 15904458 34353145)) (.spT (.lf 12711057 27272019) (.lf 15796264 34059477)))) (.spC (.spC (.spT (.lf 12515406 26973850) (.lf 15705608 33783703)) (.spT (.lf 12442217 26692453) (.lf 15613762 33523474))) (.spC (.spT (.lf 12381652 26482209) (.lf 15537759 33279979)) (.spT (.lf 12309315 26144047) (.lf 15446983 33022781))))) (.spC (.spC (.spC (.spT (.lf 12238777 25930875) (.lf 15358465 32770191)) (.spT (.lf 11940327 25620263) (.lf 15283618 32545653))) (.spC (.spT (.lf 12001176 25431222) (.lf 15209411 32322987)) (.spT (.lf 11931062 25234533) (.lf 15120554 32086034)))) (.spC (.spC (.spT (.lf 11754853 24943291) (.lf 15046212 31878654)) (.spT (.lf 11709025 24765020) (.lf 14987552 31673345))) (.spC (.spT (.lf 11652074 24580128) (.lf 14914655 31454852)) (.spT (.lf 11595345 24424805) (.lf 14842042 31266059)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11486077 24139666) (.lf 14776059 31065943)) (.spT (.lf 11383803 23979448) (.lf 14718452 30878722))) (.spC (.spT (.lf 11328401 23826741) (.lf 14646822 30692439)) (.spT (.lf 11284236 23553942) (.lf 14589719 30506855)))) (.spC (.spC (.spT (.lf 11240240 23410621) (.lf 14532835 30336426)) (.spT (.lf 11083323 23267648) (.lf 14476177 30166451))) (.spC (.spT (.lf 11152767 23125231) (.lf 14419739 29997138)) (.spT (.lf 10997072 22871155) (.lf 14363522 29828486))))) (.spC (.spC (.spC (.spT (.lf 10954174 22744757) (.lf 14307493 29674948)) (.spT (.lf 10911468 22604436) (.lf 14251713 29507609))) (.spC (.spT (.lf 10879625 22430356) (.lf 14210123 29368893)) (.spT (.lf 10737091 22242819) (.lf 14168532 29216394)))) (.spC (.spC (.spT (.lf 10695474 22132879) (.lf 14113615 29079423)) (.spT (.lf 10664200 22015631) (.lf 14072347 28941864))) (.spC (.spT (.lf 10622564 21782034) (.lf 14017403 28790736)) (.spT (.lf 10591473 21665792) (.lf 13976377 28653981))))))) = true) :=
  ⟨c4_B11_sub_15, c4_B11_sub_16, c4_B11_sub_17, c4_B11_sub_18, c4_B11_sub_19, c4_B11_sub_20, c4_B11_sub_21, c4_B11_sub_22, c4_B11_bot_s0_3, c4_B11_sub_24⟩
