-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:29:22.635568+00:00
-- url     : https://prove2.me/submissions/d70d9748-e680-4cd5-ac58-20ba75670a33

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

private theorem c4_B9_sub_15_p0 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7970011 15992206) (.lf 9624164 19300512)) (.spT (.lf 7954520 15951872) (.lf 9605458 19253748))) (.lf 12904285 25907520)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p1 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7931269 15901794) (.lf 9577381 19194018)) (.spT (.lf 7915808 15824199) (.lf 9558712 19147345))) (.lf 12879106 25806803)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p2 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7900323 15779176) (.lf 9540013 19095821)) (.spT (.lf 7884915 15701937) (.lf 9521407 19049307))) (.lf 12835110 25699970)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p3 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7862731 15654037) (.lf 9494619 18991989)) (.spT (.lf 7855127 15611353) (.lf 9485436 18946077))) (.lf 12803805 25612316)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p4 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7765785 15564877) (.lf 9466862 18893071)) (.spT (.lf 7816999 15528755) (.lf 9439396 18847293))) (.lf 12766375 25512355)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p5 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7735641 15485251) (.lf 9430115 18800526)) (.spT (.lf 7720650 15455125) (.lf 9411839 18763975))) (.lf 12741465 25425170)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p6 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7698082 15405116) (.lf 9384328 18704294)) (.spT (.lf 7683134 15365967) (.lf 9366106 18658739))) (.lf 12704221 25325858)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p7 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7675551 15256123) (.lf 9356862 18618745)) (.spT (.lf 7645743 15214675) (.lf 9320525 18564239))) (.lf 12667038 25239097)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p8 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7642333 15210540) (.lf 9316368 18522218)) (.spT (.lf 7620031 15138606) (.lf 9289180 18476905))) (.lf 12636756 25153931)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p9 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7608870 15100637) (.lf 9275575 18434046)) (.spT (.lf 7594038 15061932) (.lf 9257494 18388844))) (.lf 12605950 25067674)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p10 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7575498 15027254) (.lf 9234893 18346043)) (.spT (.lf 7564401 14987023) (.lf 9221365 18300951))) (.lf 12575173 24981512)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p11 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7549650 14950923) (.lf 9203383 18258389)) (.spT (.lf 7534891 14912407) (.lf 9185390 18213407))) (.lf 12544517 24895675)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p12 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7520123 14872927) (.lf 9167388 18167457)) (.spT (.lf 7433912 14771985) (.lf 9149431 18131542))) (.lf 12519932 24809692)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p13 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7423076 14731751) (.lf 9136094 18086411)) (.spT (.lf 7408521 14693544) (.lf 9118180 18041626))) (.lf 12489425 24730374)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p14 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7390453 14656741) (.lf 9095942 17996658)) (.spT (.lf 7418690 14628749) (.lf 9087007 17965385))) (.lf 12458966 24651224)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_15_p15 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7368787 14588751) (.lf 9069277 17918876)) (.spT (.lf 7354296 14559629) (.lf 9051441 17883206))) (.lf 12434656 24578293)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_15 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7970011 15992206) (.lf 9624164 19300512)) (.spT (.lf 7954520 15951872) (.lf 9605458 19253748))) (.lf 12904285 25907520)) (.spT (.spC (.spT (.lf 7931269 15901794) (.lf 9577381 19194018)) (.spT (.lf 7915808 15824199) (.lf 9558712 19147345))) (.lf 12879106 25806803))) (.spC (.spT (.spC (.spT (.lf 7900323 15779176) (.lf 9540013 19095821)) (.spT (.lf 7884915 15701937) (.lf 9521407 19049307))) (.lf 12835110 25699970)) (.spT (.spC (.spT (.lf 7862731 15654037) (.lf 9494619 18991989)) (.spT (.lf 7855127 15611353) (.lf 9485436 18946077))) (.lf 12803805 25612316)))) (.spC (.spC (.spT (.spC (.spT (.lf 7765785 15564877) (.lf 9466862 18893071)) (.spT (.lf 7816999 15528755) (.lf 9439396 18847293))) (.lf 12766375 25512355)) (.spT (.spC (.spT (.lf 7735641 15485251) (.lf 9430115 18800526)) (.spT (.lf 7720650 15455125) (.lf 9411839 18763975))) (.lf 12741465 25425170))) (.spC (.spT (.spC (.spT (.lf 7698082 15405116) (.lf 9384328 18704294)) (.spT (.lf 7683134 15365967) (.lf 9366106 18658739))) (.lf 12704221 25325858)) (.spT (.spC (.spT (.lf 7675551 15256123) (.lf 9356862 18618745)) (.spT (.lf 7645743 15214675) (.lf 9320525 18564239))) (.lf 12667038 25239097))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7642333 15210540) (.lf 9316368 18522218)) (.spT (.lf 7620031 15138606) (.lf 9289180 18476905))) (.lf 12636756 25153931)) (.spT (.spC (.spT (.lf 7608870 15100637) (.lf 9275575 18434046)) (.spT (.lf 7594038 15061932) (.lf 9257494 18388844))) (.lf 12605950 25067674))) (.spC (.spT (.spC (.spT (.lf 7575498 15027254) (.lf 9234893 18346043)) (.spT (.lf 7564401 14987023) (.lf 9221365 18300951))) (.lf 12575173 24981512)) (.spT (.spC (.spT (.lf 7549650 14950923) (.lf 9203383 18258389)) (.spT (.lf 7534891 14912407) (.lf 9185390 18213407))) (.lf 12544517 24895675)))) (.spC (.spC (.spT (.spC (.spT (.lf 7520123 14872927) (.lf 9167388 18167457)) (.spT (.lf 7433912 14771985) (.lf 9149431 18131542))) (.lf 12519932 24809692)) (.spT (.spC (.spT (.lf 7423076 14731751) (.lf 9136094 18086411)) (.spT (.lf 7408521 14693544) (.lf 9118180 18041626))) (.lf 12489425 24730374))) (.spC (.spT (.spC (.spT (.lf 7390453 14656741) (.lf 9095942 17996658)) (.spT (.lf 7418690 14628749) (.lf 9087007 17965385))) (.lf 12458966 24651224)) (.spT (.spC (.spT (.lf 7368787 14588751) (.lf 9069277 17918876)) (.spT (.lf 7354296 14559629) (.lf 9051441 17883206))) (.lf 12434656 24578293)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) c4_B9_sub_15_p0 c4_B9_sub_15_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) c4_B9_sub_15_p2 c4_B9_sub_15_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) c4_B9_sub_15_p4 c4_B9_sub_15_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) c4_B9_sub_15_p6 c4_B9_sub_15_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) c4_B9_sub_15_p8 c4_B9_sub_15_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) c4_B9_sub_15_p10 c4_B9_sub_15_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) c4_B9_sub_15_p12 c4_B9_sub_15_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) c4_B9_sub_15_p14 c4_B9_sub_15_p15))))

private theorem c4_B9_sub_16_p0 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 28060955 59731232) (.lf 28060955 59731232)) (.spC (.lf 27410895 57672706) (.lf 27410895 57672706))) (.spC (.spC (.lf 26936425 56087405) (.lf 26936425 56087405)) (.spC (.lf 26622603 54832115) (.lf 26622603 54832115)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_16_p1 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 26374132 53749135) (.lf 26374132 53749135)) (.spC (.lf 26168886 52876838) (.lf 26168886 52876838))) (.spC (.spC (.lf 26016446 52138700) (.lf 26016446 52138700)) (.spC (.lf 25940226 51554346) (.lf 25940226 51554346)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_16 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 28060955 59731232) (.lf 28060955 59731232)) (.spC (.lf 27410895 57672706) (.lf 27410895 57672706))) (.spC (.spC (.lf 26936425 56087405) (.lf 26936425 56087405)) (.spC (.lf 26622603 54832115) (.lf 26622603 54832115)))) (.spC (.spC (.spC (.lf 26374132 53749135) (.lf 26374132 53749135)) (.spC (.lf 26168886 52876838) (.lf 26168886 52876838))) (.spC (.spC (.lf 26016446 52138700) (.lf 26016446 52138700)) (.spC (.lf 25940226 51554346) (.lf 25940226 51554346))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B9_sub_16_p0 c4_B9_sub_16_p1)

private theorem c4_B9_sub_17_p0 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 46269213 99030233) (.lf 46269213 99030233)) (.spC (.lf 45954151 97049839) (.lf 45954151 97049839))) (.spC (.spC (.lf 45775863 95577215) (.lf 45775863 95577215)) (.spC (.lf 45686544 94416071) (.lf 45686544 94416071)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_17_p1 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 45686718 93485187) (.lf 45686718 93485187)) (.spC (.lf 45776037 92770634) (.lf 45776037 92770634))) (.spC (.spC (.lf 45865356 92189929) (.lf 45865356 92189929)) (.spC (.lf 45999859 91696753) (.lf 45999859 91696753)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_17 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 46269213 99030233) (.lf 46269213 99030233)) (.spC (.lf 45954151 97049839) (.lf 45954151 97049839))) (.spC (.spC (.lf 45775863 95577215) (.lf 45775863 95577215)) (.spC (.lf 45686544 94416071) (.lf 45686544 94416071)))) (.spC (.spC (.spC (.lf 45686718 93485187) (.lf 45686718 93485187)) (.spC (.lf 45776037 92770634) (.lf 45776037 92770634))) (.spC (.spC (.lf 45865356 92189929) (.lf 45865356 92189929)) (.spC (.lf 45999859 91696753) (.lf 45999859 91696753))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B9_sub_17_p0 c4_B9_sub_17_p1)

private theorem c4_B9_sub_18_p0 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 82596465 177881507) (.lf 82596465 177881507)) (.spC (.lf 82919739 176265138) (.lf 82919739 176265138))) (.spC (.lf 83487605 174560589) (.lf 83487605 174560589))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_18_p1 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 84471810 173240627) (.lf 84471810 173240627)) (.spC (.lf 85633505 172576801) (.lf 85633505 172576801))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_18 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 82596465 177881507) (.lf 82596465 177881507)) (.spC (.lf 82919739 176265138) (.lf 82919739 176265138))) (.spC (.lf 83487605 174560589) (.lf 83487605 174560589))) (.spC (.spC (.lf 84471810 173240627) (.lf 84471810 173240627)) (.spC (.lf 85633505 172576801) (.lf 85633505 172576801)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B9_sub_18_p0 c4_B9_sub_18_p1)

theorem c4_B9_sub_19 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 155570719 336972059) (.lf 155570719 336972059)) (.spC (.lf 158326893 335440851) (.lf 158326893 335440851))) (.spC (.spC (.lf 161299937 334957392) (.lf 161299937 334957392)) (.spC (.lf 164319345 335434141) (.lf 164319345 335434141)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_20 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 252145417 554105069) (.lf 298839012 663835019)) (.lf 301786143 663245593)) (.spC (.lf 312585607 665043343) (.lf 315668305 665659882))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_21 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 491086290 1109978655) (.lf 582028196 1337333419)) (.spT (.lf 513676259 1116017198) (.lf 608801493 1344317758))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_22 :
    evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 955910884 2255003206) (.lf 955910884 2255003206)) (.lf 1122537551 2711034086)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7970011 15992206) (.lf 9624164 19300512)) (.spT (.lf 7954520 15951872) (.lf 9605458 19253748))) (.lf 12904285 25907520)) (.spT (.spC (.spT (.lf 7931269 15901794) (.lf 9577381 19194018)) (.spT (.lf 7915808 15824199) (.lf 9558712 19147345))) (.lf 12879106 25806803))) (.spC (.spT (.spC (.spT (.lf 7900323 15779176) (.lf 9540013 19095821)) (.spT (.lf 7884915 15701937) (.lf 9521407 19049307))) (.lf 12835110 25699970)) (.spT (.spC (.spT (.lf 7862731 15654037) (.lf 9494619 18991989)) (.spT (.lf 7855127 15611353) (.lf 9485436 18946077))) (.lf 12803805 25612316)))) (.spC (.spC (.spT (.spC (.spT (.lf 7765785 15564877) (.lf 9466862 18893071)) (.spT (.lf 7816999 15528755) (.lf 9439396 18847293))) (.lf 12766375 25512355)) (.spT (.spC (.spT (.lf 7735641 15485251) (.lf 9430115 18800526)) (.spT (.lf 7720650 15455125) (.lf 9411839 18763975))) (.lf 12741465 25425170))) (.spC (.spT (.spC (.spT (.lf 7698082 15405116) (.lf 9384328 18704294)) (.spT (.lf 7683134 15365967) (.lf 9366106 18658739))) (.lf 12704221 25325858)) (.spT (.spC (.spT (.lf 7675551 15256123) (.lf 9356862 18618745)) (.spT (.lf 7645743 15214675) (.lf 9320525 18564239))) (.lf 12667038 25239097))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7642333 15210540) (.lf 9316368 18522218)) (.spT (.lf 7620031 15138606) (.lf 9289180 18476905))) (.lf 12636756 25153931)) (.spT (.spC (.spT (.lf 7608870 15100637) (.lf 9275575 18434046)) (.spT (.lf 7594038 15061932) (.lf 9257494 18388844))) (.lf 12605950 25067674))) (.spC (.spT (.spC (.spT (.lf 7575498 15027254) (.lf 9234893 18346043)) (.spT (.lf 7564401 14987023) (.lf 9221365 18300951))) (.lf 12575173 24981512)) (.spT (.spC (.spT (.lf 7549650 14950923) (.lf 9203383 18258389)) (.spT (.lf 7534891 14912407) (.lf 9185390 18213407))) (.lf 12544517 24895675)))) (.spC (.spC (.spT (.spC (.spT (.lf 7520123 14872927) (.lf 9167388 18167457)) (.spT (.lf 7433912 14771985) (.lf 9149431 18131542))) (.lf 12519932 24809692)) (.spT (.spC (.spT (.lf 7423076 14731751) (.lf 9136094 18086411)) (.spT (.lf 7408521 14693544) (.lf 9118180 18041626))) (.lf 12489425 24730374))) (.spC (.spT (.spC (.spT (.lf 7390453 14656741) (.lf 9095942 17996658)) (.spT (.lf 7418690 14628749) (.lf 9087007 17965385))) (.lf 12458966 24651224)) (.spT (.spC (.spT (.lf 7368787 14588751) (.lf 9069277 17918876)) (.spT (.lf 7354296 14559629) (.lf 9051441 17883206))) (.lf 12434656 24578293)))))) = true) ∧
    (evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 28060955 59731232) (.lf 28060955 59731232)) (.spC (.lf 27410895 57672706) (.lf 27410895 57672706))) (.spC (.spC (.lf 26936425 56087405) (.lf 26936425 56087405)) (.spC (.lf 26622603 54832115) (.lf 26622603 54832115)))) (.spC (.spC (.spC (.lf 26374132 53749135) (.lf 26374132 53749135)) (.spC (.lf 26168886 52876838) (.lf 26168886 52876838))) (.spC (.spC (.lf 26016446 52138700) (.lf 26016446 52138700)) (.spC (.lf 25940226 51554346) (.lf 25940226 51554346))))) = true) ∧
    (evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 46269213 99030233) (.lf 46269213 99030233)) (.spC (.lf 45954151 97049839) (.lf 45954151 97049839))) (.spC (.spC (.lf 45775863 95577215) (.lf 45775863 95577215)) (.spC (.lf 45686544 94416071) (.lf 45686544 94416071)))) (.spC (.spC (.spC (.lf 45686718 93485187) (.lf 45686718 93485187)) (.spC (.lf 45776037 92770634) (.lf 45776037 92770634))) (.spC (.spC (.lf 45865356 92189929) (.lf 45865356 92189929)) (.spC (.lf 45999859 91696753) (.lf 45999859 91696753))))) = true) ∧
    (evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 82596465 177881507) (.lf 82596465 177881507)) (.spC (.lf 82919739 176265138) (.lf 82919739 176265138))) (.spC (.lf 83487605 174560589) (.lf 83487605 174560589))) (.spC (.spC (.lf 84471810 173240627) (.lf 84471810 173240627)) (.spC (.lf 85633505 172576801) (.lf 85633505 172576801)))) = true) ∧
    (evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 155570719 336972059) (.lf 155570719 336972059)) (.spC (.lf 158326893 335440851) (.lf 158326893 335440851))) (.spC (.spC (.lf 161299937 334957392) (.lf 161299937 334957392)) (.spC (.lf 164319345 335434141) (.lf 164319345 335434141)))) = true) ∧
    (evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 252145417 554105069) (.lf 298839012 663835019)) (.lf 301786143 663245593)) (.spC (.lf 312585607 665043343) (.lf 315668305 665659882))) = true) ∧
    (evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 491086290 1109978655) (.lf 582028196 1337333419)) (.spT (.lf 513676259 1116017198) (.lf 608801493 1344317758))) = true) ∧
    (evalC4Tree fn4_B9_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 955910884 2255003206) (.lf 955910884 2255003206)) (.lf 1122537551 2711034086)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) :=
  ⟨c4_B9_sub_15, c4_B9_sub_16, c4_B9_sub_17, c4_B9_sub_18, c4_B9_sub_19, c4_B9_sub_20, c4_B9_sub_21, c4_B9_sub_22, c4_B9_bot_s0_3⟩
