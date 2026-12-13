-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:50:42.220308+00:00
-- url     : https://prove2.me/submissions/891849f9-f039-4a2a-aafa-fa8dd4afc846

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_17_p0 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10049934 13404525) (.lf 12135769 16154035)) (.spT (.lf 10025386 13363813) (.lf 12106126 16106607))) (.lf 16273689 21684547)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p1 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10002143 13290882) (.lf 12078059 16074498)) (.spT (.lf 9982665 13255141) (.lf 12054538 16033336))) (.lf 16226059 21605163)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p2 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9958283 13224582) (.lf 12025097 15995991)) (.spT (.lf 9934007 13190297) (.lf 11995781 15954950))) (.lf 16178537 21533911)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p3 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9867875 13135195) (.lf 11972398 15917842)) (.spT (.lf 9848602 13082216) (.lf 11949014 15882766))) (.lf 16131231 21462952)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p4 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9824636 13044065) (.lf 11919937 15837800)) (.spT (.lf 9800615 13010094) (.lf 11890793 15796999))) (.lf 16084108 21384199)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p5 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9782849 12980890) (.lf 11869239 15762742)) (.spT (.lf 9763890 12940276) (.lf 11846237 15716738))) (.lf 16037078 21321493)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p6 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9730536 12913555) (.lf 11805769 15680532)) (.spT (.lf 9711642 12849977) (.lf 11782845 15657608))) (.lf 15982294 21243217)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p7 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9646755 12803984) (.lf 11759854 15606137)) (.spT (.lf 9627987 12786557) (.lf 11736975 15583258))) (.lf 15951110 21180847)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p8 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9614285 12758009) (.lf 11720271 15550730)) (.spT (.lf 9595580 12717838) (.lf 11697469 15505126))) (.lf 15897419 21104250)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p9 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9572176 12699000) (.lf 11668939 15479490)) (.spT (.lf 9548852 12660283) (.lf 11640505 15433997))) (.lf 15858644 21042211)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p10 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9530213 12628819) (.lf 11617784 15397119)) (.spT (.lf 9466306 12554896) (.lf 11595093 15363083))) (.lf 15819961 20980308)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p11 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9447862 12532431) (.lf 11572501 15335146)) (.spT (.lf 9420156 12495400) (.lf 11538564 15289897))) (.lf 15773704 20903213)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p12 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9411127 12473313) (.lf 11527504 15265130)) (.spT (.lf 9392710 12444938) (.lf 11504946 15231292))) (.lf 15727746 20849613)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p13 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9374382 12416847) (.lf 11482497 15197764)) (.spT (.lf 9356001 12366145) (.lf 11459982 15163992))) (.lf 15697057 20788236)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p14 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9328609 12312811) (.lf 11426430 15124784)) (.spT (.lf 9297150 12293124) (.lf 11415206 15102335))) (.lf 19808423 26351563)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_17_p15 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9279009 12259706) (.lf 11392932 15063435)) (.spT (.lf 9251637 12234369) (.lf 11359325 15029828))) (.lf 19769772 26279511)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_17 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10049934 13404525) (.lf 12135769 16154035)) (.spT (.lf 10025386 13363813) (.lf 12106126 16106607))) (.lf 16273689 21684547)) (.spT (.spC (.spT (.lf 10002143 13290882) (.lf 12078059 16074498)) (.spT (.lf 9982665 13255141) (.lf 12054538 16033336))) (.lf 16226059 21605163))) (.spC (.spT (.spC (.spT (.lf 9958283 13224582) (.lf 12025097 15995991)) (.spT (.lf 9934007 13190297) (.lf 11995781 15954950))) (.lf 16178537 21533911)) (.spT (.spC (.spT (.lf 9867875 13135195) (.lf 11972398 15917842)) (.spT (.lf 9848602 13082216) (.lf 11949014 15882766))) (.lf 16131231 21462952)))) (.spC (.spC (.spT (.spC (.spT (.lf 9824636 13044065) (.lf 11919937 15837800)) (.spT (.lf 9800615 13010094) (.lf 11890793 15796999))) (.lf 16084108 21384199)) (.spT (.spC (.spT (.lf 9782849 12980890) (.lf 11869239 15762742)) (.spT (.lf 9763890 12940276) (.lf 11846237 15716738))) (.lf 16037078 21321493))) (.spC (.spT (.spC (.spT (.lf 9730536 12913555) (.lf 11805769 15680532)) (.spT (.lf 9711642 12849977) (.lf 11782845 15657608))) (.lf 15982294 21243217)) (.spT (.spC (.spT (.lf 9646755 12803984) (.lf 11759854 15606137)) (.spT (.lf 9627987 12786557) (.lf 11736975 15583258))) (.lf 15951110 21180847))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9614285 12758009) (.lf 11720271 15550730)) (.spT (.lf 9595580 12717838) (.lf 11697469 15505126))) (.lf 15897419 21104250)) (.spT (.spC (.spT (.lf 9572176 12699000) (.lf 11668939 15479490)) (.spT (.lf 9548852 12660283) (.lf 11640505 15433997))) (.lf 15858644 21042211))) (.spC (.spT (.spC (.spT (.lf 9530213 12628819) (.lf 11617784 15397119)) (.spT (.lf 9466306 12554896) (.lf 11595093 15363083))) (.lf 15819961 20980308)) (.spT (.spC (.spT (.lf 9447862 12532431) (.lf 11572501 15335146)) (.spT (.lf 9420156 12495400) (.lf 11538564 15289897))) (.lf 15773704 20903213)))) (.spC (.spC (.spT (.spC (.spT (.lf 9411127 12473313) (.lf 11527504 15265130)) (.spT (.lf 9392710 12444938) (.lf 11504946 15231292))) (.lf 15727746 20849613)) (.spT (.spC (.spT (.lf 9374382 12416847) (.lf 11482497 15197764)) (.spT (.lf 9356001 12366145) (.lf 11459982 15163992))) (.lf 15697057 20788236))) (.spC (.spT (.spC (.spT (.lf 9328609 12312811) (.lf 11426430 15124784)) (.spT (.lf 9297150 12293124) (.lf 11415206 15102335))) (.lf 19808423 26351563)) (.spT (.spC (.spT (.lf 9279009 12259706) (.lf 11392932 15063435)) (.spT (.lf 9251637 12234369) (.lf 11359325 15029828))) (.lf 19769772 26279511)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) c4_B4_sub_17_p0 c4_B4_sub_17_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) c4_B4_sub_17_p2 c4_B4_sub_17_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) c4_B4_sub_17_p4 c4_B4_sub_17_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) c4_B4_sub_17_p6 c4_B4_sub_17_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) c4_B4_sub_17_p8 c4_B4_sub_17_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) c4_B4_sub_17_p10 c4_B4_sub_17_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) c4_B4_sub_17_p12 c4_B4_sub_17_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) c4_B4_sub_17_p14 c4_B4_sub_17_p15))))

private theorem c4_B4_sub_18_p0 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 36165850 49641654) (.lf 36165850 49641654)) (.spC (.lf 35606223 48802214) (.lf 35606223 48802214))) (.spC (.spC (.lf 35191365 48042452) (.lf 35191365 48042452)) (.spC (.lf 34781369 47359124) (.lf 34781369 47359124)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_18_p1 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 34450194 46794246) (.lf 34450194 46794246)) (.spC (.lf 34148880 46258578) (.lf 34148880 46258578))) (.spC (.spC (.lf 33915986 45826562) (.lf 33915986 45826562)) (.spC (.lf 33652049 45397663) (.lf 33652049 45397663)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_18_p2 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33468300 45028532) (.lf 33468300 45028532)) (.spC (.lf 33272960 44670408) (.lf 33272960 44670408))) (.spC (.spC (.lf 33078253 44378221) (.lf 33078253 44378221)) (.spC (.lf 32949293 44104181) (.lf 32949293 44104181)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_18_p3 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 32821983 43832939) (.lf 32821983 43832939)) (.spC (.lf 32725919 43608789) (.spC (.lf 32693960 43560850) (.lf 32693960 43560850)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_18_p4 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 32646348 43465518) (.lf 32646348 43465518)) (.spC (.lf 32598550 43353988) (.lf 32598550 43353988))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_18_p5 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 32566684 43274370) (.spT (.lf 33225140 33225140) (.lf 32550782 43242567))) (.spC (.spT (.lf 33188774 33188774) (.lf 32519026 43194940)) (.spT (.lf 33153250 33153250) (.lf 32503147 43163183)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_18 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36165850 49641654) (.lf 36165850 49641654)) (.spC (.lf 35606223 48802214) (.lf 35606223 48802214))) (.spC (.spC (.lf 35191365 48042452) (.lf 35191365 48042452)) (.spC (.lf 34781369 47359124) (.lf 34781369 47359124)))) (.spC (.spC (.spC (.lf 34450194 46794246) (.lf 34450194 46794246)) (.spC (.lf 34148880 46258578) (.lf 34148880 46258578))) (.spC (.spC (.lf 33915986 45826562) (.lf 33915986 45826562)) (.spC (.lf 33652049 45397663) (.lf 33652049 45397663))))) (.spC (.spC (.spC (.spC (.lf 33468300 45028532) (.lf 33468300 45028532)) (.spC (.lf 33272960 44670408) (.lf 33272960 44670408))) (.spC (.spC (.lf 33078253 44378221) (.lf 33078253 44378221)) (.spC (.lf 32949293 44104181) (.lf 32949293 44104181)))) (.spC (.spC (.spC (.lf 32821983 43832939) (.lf 32821983 43832939)) (.spC (.lf 32725919 43608789) (.spC (.lf 32693960 43560850) (.lf 32693960 43560850)))) (.spC (.spC (.spC (.lf 32646348 43465518) (.lf 32646348 43465518)) (.spC (.lf 32598550 43353988) (.lf 32598550 43353988))) (.spC (.spC (.lf 32566684 43274370) (.spT (.lf 33225140 33225140) (.lf 32550782 43242567))) (.spC (.spT (.lf 33188774 33188774) (.lf 32519026 43194940)) (.spT (.lf 33153250 33153250) (.lf 32503147 43163183)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B4_sub_18_p0 c4_B4_sub_18_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B4_sub_18_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B4_sub_18_p3 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) c4_B4_sub_18_p4 c4_B4_sub_18_p5))))

private theorem c4_B4_sub_19_p0 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 59423743 81962063) (.lf 59423743 81962063)) (.spC (.lf 59076912 81268401) (.lf 59076912 81268401))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_19_p1 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 58732326 80579901) (.spT (.lf 60469163 60469163) (.lf 58674970 80465190))) (.spC (.spT (.lf 60253192 60253192) (.lf 58560482 80178858)) (.spT (.lf 60053078 60053078) (.lf 58446218 79893197)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_19_p2 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59867558 59867558) (.lf 58333222 79667869)) (.spT (.lf 59695497 59695497) (.lf 58219401 79440227))) (.spC (.spT (.lf 59535873 59535873) (.lf 58134119 79241179)) (.spT (.lf 59387759 59387759) (.lf 58077375 79042575)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_19_p3 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59250318 59250318) (.lf 58020907 78872674)) (.spT (.lf 59122789 59122789) (.lf 57964274 78702774))) (.spC (.spT (.lf 59004478 59004478) (.lf 57879434 78533012)) (.spT (.lf 58894755 58894755) (.lf 57851173 78391705)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_19_p4 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58793043 58793043) (.lf 57826495 78258695)) (.spT (.lf 58698812 58698812) (.lf 57770052 78117586))) (.spC (.spT (.lf 58611578 58611578) (.lf 57770052 78004754)) (.spT (.lf 58530897 58530897) (.lf 57741857 77891977)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_19_p5 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58456358 58456358) (.lf 57713691 77779365)) (.spT (.lf 58387583 58387583) (.lf 57713691 77694824))) (.spC (.spT (.lf 58324225 58324225) (.lf 57685524 77610351)) (.spT (.lf 58265961 58265961) (.lf 57685524 77525850)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_19_p6 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58212493 58212493) (.lf 57685524 77441817)) (.spT (.lf 58163545 58163545) (.lf 57685524 77385484))) (.spC (.spT (.lf 58118859 58118859) (.lf 57685524 77300984)) (.spT (.lf 58078197 58078197) (.lf 57685524 77244650)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_19_p7 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58041337 58041337) (.lf 57713704 77216415)) (.spT (.lf 58008073 58008073) (.lf 57713704 77160054))) (.spC (.spT (.lf 57978212 57978212) (.lf 57741885 77103706)) (.spT (.lf 57951573 57951573) (.lf 57741885 77047318)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_19 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 59423743 81962063) (.lf 59423743 81962063)) (.spC (.lf 59076912 81268401) (.lf 59076912 81268401))) (.spC (.spC (.lf 58732326 80579901) (.spT (.lf 60469163 60469163) (.lf 58674970 80465190))) (.spC (.spT (.lf 60253192 60253192) (.lf 58560482 80178858)) (.spT (.lf 60053078 60053078) (.lf 58446218 79893197))))) (.spC (.spC (.spC (.spT (.lf 59867558 59867558) (.lf 58333222 79667869)) (.spT (.lf 59695497 59695497) (.lf 58219401 79440227))) (.spC (.spT (.lf 59535873 59535873) (.lf 58134119 79241179)) (.spT (.lf 59387759 59387759) (.lf 58077375 79042575)))) (.spC (.spC (.spT (.lf 59250318 59250318) (.lf 58020907 78872674)) (.spT (.lf 59122789 59122789) (.lf 57964274 78702774))) (.spC (.spT (.lf 59004478 59004478) (.lf 57879434 78533012)) (.spT (.lf 58894755 58894755) (.lf 57851173 78391705)))))) (.spC (.spC (.spC (.spC (.spT (.lf 58793043 58793043) (.lf 57826495 78258695)) (.spT (.lf 58698812 58698812) (.lf 57770052 78117586))) (.spC (.spT (.lf 58611578 58611578) (.lf 57770052 78004754)) (.spT (.lf 58530897 58530897) (.lf 57741857 77891977)))) (.spC (.spC (.spT (.lf 58456358 58456358) (.lf 57713691 77779365)) (.spT (.lf 58387583 58387583) (.lf 57713691 77694824))) (.spC (.spT (.lf 58324225 58324225) (.lf 57685524 77610351)) (.spT (.lf 58265961 58265961) (.lf 57685524 77525850))))) (.spC (.spC (.spC (.spT (.lf 58212493 58212493) (.lf 57685524 77441817)) (.spT (.lf 58163545 58163545) (.lf 57685524 77385484))) (.spC (.spT (.lf 58118859 58118859) (.lf 57685524 77300984)) (.spT (.lf 58078197 58078197) (.lf 57685524 77244650)))) (.spC (.spC (.spT (.lf 58041337 58041337) (.lf 57713704 77216415)) (.spT (.lf 58008073 58008073) (.lf 57713704 77160054))) (.spC (.spT (.lf 57978212 57978212) (.lf 57741885 77103706)) (.spT (.lf 57951573 57951573) (.lf 57741885 77047318))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B4_sub_19_p0 c4_B4_sub_19_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) c4_B4_sub_19_p2 c4_B4_sub_19_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) c4_B4_sub_19_p4 c4_B4_sub_19_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) c4_B4_sub_19_p6 c4_B4_sub_19_p7)))

private theorem c4_B4_sub_20_p0 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 108168041 108168041) (.lf 105601477 147274750)) (.spT (.lf 107792649 107792649) (.lf 105549914 146707554))) (.spC (.spT (.lf 107502837 107502837) (.lf 105549964 146295803)) (.spT (.lf 107283844 107283844) (.lf 105549964 145883499)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_20_p1 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 107123969 107123969) (.lf 105601578 145624623)) (.spT (.lf 107013830 107013830) (.lf 105704805 145418169))) (.spC (.spT (.lf 106945827 106945827) (.lf 105859747 145263126)) (.spT (.lf 106913739 106913739) (.lf 106014891 145107982)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_20_p2 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 106912435 106912435) (.lf 106166759 145053708)) (.spT (.lf 106937648 106937648) (.lf 106374319 145001819))) (.spC (.spT (.lf 106985807 106985807) (.lf 106582285 145001819)) (.spT (.lf 107053898 107053898) (.lf 106842750 145053912)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_20_p3 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 107139370 107139370) (.lf 107051916 145053734)) (.spT (.lf 107240045 107240045) (.lf 107313529 145158379))) (.spC (.spT (.lf 107354058 107354058) (.lf 107575653 145210753)) (.spT (.lf 91365449 122579807) (.lf 107785967 145315910)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_20 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 108168041 108168041) (.lf 105601477 147274750)) (.spT (.lf 107792649 107792649) (.lf 105549914 146707554))) (.spC (.spT (.lf 107502837 107502837) (.lf 105549964 146295803)) (.spT (.lf 107283844 107283844) (.lf 105549964 145883499)))) (.spC (.spC (.spT (.lf 107123969 107123969) (.lf 105601578 145624623)) (.spT (.lf 107013830 107013830) (.lf 105704805 145418169))) (.spC (.spT (.lf 106945827 106945827) (.lf 105859747 145263126)) (.spT (.lf 106913739 106913739) (.lf 106014891 145107982))))) (.spC (.spC (.spC (.spT (.lf 106912435 106912435) (.lf 106166759 145053708)) (.spT (.lf 106937648 106937648) (.lf 106374319 145001819))) (.spC (.spT (.lf 106985807 106985807) (.lf 106582285 145001819)) (.spT (.lf 107053898 107053898) (.lf 106842750 145053912)))) (.spC (.spC (.spT (.lf 107139370 107139370) (.lf 107051916 145053734)) (.spT (.lf 107240045 107240045) (.lf 107313529 145158379))) (.spC (.spT (.lf 107354058 107354058) (.lf 107575653 145210753)) (.spT (.lf 91365449 122579807) (.lf 107785967 145315910)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B4_sub_20_p0 c4_B4_sub_20_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B4_sub_20_p2 c4_B4_sub_20_p3))

private theorem c4_B4_sub_21_p0 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 167073574 235319178) (.lf 197100622 279974788)) (.spT (.lf 167198630 234886002) (.lf 198161340 279781930))) (.spC (.spT (.lf 168262569 234792983) (.lf 199422304 279974599)) (.spT (.lf 169251379 234918110) (.lf 200594227 280365240)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_21_p1 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 170100885 235361405) (.lf 202068800 281142617)) (.spT (.lf 171184330 235861843) (.lf 203355863 281934656))) (.spC (.spT (.lf 172042391 236320710) (.lf 204850475 282732146)) (.spT (.lf 173943496 237633331) (.lf 206155255 283535087)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_21 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 167073574 235319178) (.lf 197100622 279974788)) (.spT (.lf 167198630 234886002) (.lf 198161340 279781930))) (.spC (.spT (.lf 168262569 234792983) (.lf 199422304 279974599)) (.spT (.lf 169251379 234918110) (.lf 200594227 280365240)))) (.spC (.spC (.spT (.lf 170100885 235361405) (.lf 202068800 281142617)) (.spT (.lf 171184330 235861843) (.lf 203355863 281934656))) (.spC (.spT (.lf 172042391 236320710) (.lf 204850475 282732146)) (.spT (.lf 173943496 237633331) (.lf 206155255 283535087))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B4_sub_21_p0 c4_B4_sub_21_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10049934 13404525) (.lf 12135769 16154035)) (.spT (.lf 10025386 13363813) (.lf 12106126 16106607))) (.lf 16273689 21684547)) (.spT (.spC (.spT (.lf 10002143 13290882) (.lf 12078059 16074498)) (.spT (.lf 9982665 13255141) (.lf 12054538 16033336))) (.lf 16226059 21605163))) (.spC (.spT (.spC (.spT (.lf 9958283 13224582) (.lf 12025097 15995991)) (.spT (.lf 9934007 13190297) (.lf 11995781 15954950))) (.lf 16178537 21533911)) (.spT (.spC (.spT (.lf 9867875 13135195) (.lf 11972398 15917842)) (.spT (.lf 9848602 13082216) (.lf 11949014 15882766))) (.lf 16131231 21462952)))) (.spC (.spC (.spT (.spC (.spT (.lf 9824636 13044065) (.lf 11919937 15837800)) (.spT (.lf 9800615 13010094) (.lf 11890793 15796999))) (.lf 16084108 21384199)) (.spT (.spC (.spT (.lf 9782849 12980890) (.lf 11869239 15762742)) (.spT (.lf 9763890 12940276) (.lf 11846237 15716738))) (.lf 16037078 21321493))) (.spC (.spT (.spC (.spT (.lf 9730536 12913555) (.lf 11805769 15680532)) (.spT (.lf 9711642 12849977) (.lf 11782845 15657608))) (.lf 15982294 21243217)) (.spT (.spC (.spT (.lf 9646755 12803984) (.lf 11759854 15606137)) (.spT (.lf 9627987 12786557) (.lf 11736975 15583258))) (.lf 15951110 21180847))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9614285 12758009) (.lf 11720271 15550730)) (.spT (.lf 9595580 12717838) (.lf 11697469 15505126))) (.lf 15897419 21104250)) (.spT (.spC (.spT (.lf 9572176 12699000) (.lf 11668939 15479490)) (.spT (.lf 9548852 12660283) (.lf 11640505 15433997))) (.lf 15858644 21042211))) (.spC (.spT (.spC (.spT (.lf 9530213 12628819) (.lf 11617784 15397119)) (.spT (.lf 9466306 12554896) (.lf 11595093 15363083))) (.lf 15819961 20980308)) (.spT (.spC (.spT (.lf 9447862 12532431) (.lf 11572501 15335146)) (.spT (.lf 9420156 12495400) (.lf 11538564 15289897))) (.lf 15773704 20903213)))) (.spC (.spC (.spT (.spC (.spT (.lf 9411127 12473313) (.lf 11527504 15265130)) (.spT (.lf 9392710 12444938) (.lf 11504946 15231292))) (.lf 15727746 20849613)) (.spT (.spC (.spT (.lf 9374382 12416847) (.lf 11482497 15197764)) (.spT (.lf 9356001 12366145) (.lf 11459982 15163992))) (.lf 15697057 20788236))) (.spC (.spT (.spC (.spT (.lf 9328609 12312811) (.lf 11426430 15124784)) (.spT (.lf 9297150 12293124) (.lf 11415206 15102335))) (.lf 19808423 26351563)) (.spT (.spC (.spT (.lf 9279009 12259706) (.lf 11392932 15063435)) (.spT (.lf 9251637 12234369) (.lf 11359325 15029828))) (.lf 19769772 26279511)))))) = true) ∧
    (evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36165850 49641654) (.lf 36165850 49641654)) (.spC (.lf 35606223 48802214) (.lf 35606223 48802214))) (.spC (.spC (.lf 35191365 48042452) (.lf 35191365 48042452)) (.spC (.lf 34781369 47359124) (.lf 34781369 47359124)))) (.spC (.spC (.spC (.lf 34450194 46794246) (.lf 34450194 46794246)) (.spC (.lf 34148880 46258578) (.lf 34148880 46258578))) (.spC (.spC (.lf 33915986 45826562) (.lf 33915986 45826562)) (.spC (.lf 33652049 45397663) (.lf 33652049 45397663))))) (.spC (.spC (.spC (.spC (.lf 33468300 45028532) (.lf 33468300 45028532)) (.spC (.lf 33272960 44670408) (.lf 33272960 44670408))) (.spC (.spC (.lf 33078253 44378221) (.lf 33078253 44378221)) (.spC (.lf 32949293 44104181) (.lf 32949293 44104181)))) (.spC (.spC (.spC (.lf 32821983 43832939) (.lf 32821983 43832939)) (.spC (.lf 32725919 43608789) (.spC (.lf 32693960 43560850) (.lf 32693960 43560850)))) (.spC (.spC (.spC (.lf 32646348 43465518) (.lf 32646348 43465518)) (.spC (.lf 32598550 43353988) (.lf 32598550 43353988))) (.spC (.spC (.lf 32566684 43274370) (.spT (.lf 33225140 33225140) (.lf 32550782 43242567))) (.spC (.spT (.lf 33188774 33188774) (.lf 32519026 43194940)) (.spT (.lf 33153250 33153250) (.lf 32503147 43163183)))))))) = true) ∧
    (evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 59423743 81962063) (.lf 59423743 81962063)) (.spC (.lf 59076912 81268401) (.lf 59076912 81268401))) (.spC (.spC (.lf 58732326 80579901) (.spT (.lf 60469163 60469163) (.lf 58674970 80465190))) (.spC (.spT (.lf 60253192 60253192) (.lf 58560482 80178858)) (.spT (.lf 60053078 60053078) (.lf 58446218 79893197))))) (.spC (.spC (.spC (.spT (.lf 59867558 59867558) (.lf 58333222 79667869)) (.spT (.lf 59695497 59695497) (.lf 58219401 79440227))) (.spC (.spT (.lf 59535873 59535873) (.lf 58134119 79241179)) (.spT (.lf 59387759 59387759) (.lf 58077375 79042575)))) (.spC (.spC (.spT (.lf 59250318 59250318) (.lf 58020907 78872674)) (.spT (.lf 59122789 59122789) (.lf 57964274 78702774))) (.spC (.spT (.lf 59004478 59004478) (.lf 57879434 78533012)) (.spT (.lf 58894755 58894755) (.lf 57851173 78391705)))))) (.spC (.spC (.spC (.spC (.spT (.lf 58793043 58793043) (.lf 57826495 78258695)) (.spT (.lf 58698812 58698812) (.lf 57770052 78117586))) (.spC (.spT (.lf 58611578 58611578) (.lf 57770052 78004754)) (.spT (.lf 58530897 58530897) (.lf 57741857 77891977)))) (.spC (.spC (.spT (.lf 58456358 58456358) (.lf 57713691 77779365)) (.spT (.lf 58387583 58387583) (.lf 57713691 77694824))) (.spC (.spT (.lf 58324225 58324225) (.lf 57685524 77610351)) (.spT (.lf 58265961 58265961) (.lf 57685524 77525850))))) (.spC (.spC (.spC (.spT (.lf 58212493 58212493) (.lf 57685524 77441817)) (.spT (.lf 58163545 58163545) (.lf 57685524 77385484))) (.spC (.spT (.lf 58118859 58118859) (.lf 57685524 77300984)) (.spT (.lf 58078197 58078197) (.lf 57685524 77244650)))) (.spC (.spC (.spT (.lf 58041337 58041337) (.lf 57713704 77216415)) (.spT (.lf 58008073 58008073) (.lf 57713704 77160054))) (.spC (.spT (.lf 57978212 57978212) (.lf 57741885 77103706)) (.spT (.lf 57951573 57951573) (.lf 57741885 77047318))))))) = true) ∧
    (evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 108168041 108168041) (.lf 105601477 147274750)) (.spT (.lf 107792649 107792649) (.lf 105549914 146707554))) (.spC (.spT (.lf 107502837 107502837) (.lf 105549964 146295803)) (.spT (.lf 107283844 107283844) (.lf 105549964 145883499)))) (.spC (.spC (.spT (.lf 107123969 107123969) (.lf 105601578 145624623)) (.spT (.lf 107013830 107013830) (.lf 105704805 145418169))) (.spC (.spT (.lf 106945827 106945827) (.lf 105859747 145263126)) (.spT (.lf 106913739 106913739) (.lf 106014891 145107982))))) (.spC (.spC (.spC (.spT (.lf 106912435 106912435) (.lf 106166759 145053708)) (.spT (.lf 106937648 106937648) (.lf 106374319 145001819))) (.spC (.spT (.lf 106985807 106985807) (.lf 106582285 145001819)) (.spT (.lf 107053898 107053898) (.lf 106842750 145053912)))) (.spC (.spC (.spT (.lf 107139370 107139370) (.lf 107051916 145053734)) (.spT (.lf 107240045 107240045) (.lf 107313529 145158379))) (.spC (.spT (.lf 107354058 107354058) (.lf 107575653 145210753)) (.spT (.lf 91365449 122579807) (.lf 107785967 145315910)))))) = true) ∧
    (evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 167073574 235319178) (.lf 197100622 279974788)) (.spT (.lf 167198630 234886002) (.lf 198161340 279781930))) (.spC (.spT (.lf 168262569 234792983) (.lf 199422304 279974599)) (.spT (.lf 169251379 234918110) (.lf 200594227 280365240)))) (.spC (.spC (.spT (.lf 170100885 235361405) (.lf 202068800 281142617)) (.spT (.lf 171184330 235861843) (.lf 203355863 281934656))) (.spC (.spT (.lf 172042391 236320710) (.lf 204850475 282732146)) (.spT (.lf 173943496 237633331) (.lf 206155255 283535087))))) = true) :=
  ⟨c4_B4_sub_17, c4_B4_sub_18, c4_B4_sub_19, c4_B4_sub_20, c4_B4_sub_21⟩
