-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:08:02.55928+00:00
-- url     : https://prove2.me/submissions/790dff55-5295-4637-bd68-cabd33e7b3fd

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_16_p0 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9269152 14828191) (.lf 11192938 17888760)) (.spT (.lf 9246610 14792082) (.lf 11165718 17845208))) (.lf 15022331 24013358)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p1 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9224069 14749028) (.lf 11138498 17794711)) (.spT (.lf 9206105 14711576) (.lf 11116807 17751328))) (.lf 14963821 23925594)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p2 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9188107 14680402) (.lf 11095073 17714211)) (.spT (.lf 9165719 14639131) (.lf 11068038 17665548))) (.lf 14920010 23837958)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p3 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9104671 14516425) (.lf 11046426 17623233)) (.spT (.lf 9082454 14475486) (.lf 11019470 17574713))) (.lf 14876342 23750621)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p4 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9065852 14440144) (.lf 10999327 17533705)) (.spT (.lf 9005416 14403542) (.lf 10978031 17491113))) (.lf 14847313 23670772)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p5 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8986589 14369595) (.lf 10955080 17450712)) (.spT (.lf 8960184 14325000) (.lf 10922891 17397063))) (.lf 14803900 23591181)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p6 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8944155 14290295) (.lf 10903351 17356862)) (.spT (.lf 8926787 14253906) (.lf 10882179 17314519))) (.lf 14760628 23504609)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p7 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8900660 14220965) (.lf 10850329 17272620)) (.spT (.lf 8892002 14181714) (.lf 10839774 17230401))) (.lf 14717426 23418205)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p8 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8874815 14065712) (.lf 10818822 17193028)) (.spT (.lf 8853232 14031221) (.lf 10792512 17150931))) (.lf 14674690 23347078)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p9 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8835958 13998822) (.lf 10771453 17112445)) (.spT (.lf 8818725 13962880) (.lf 10750446 17070430))) (.lf 14646056 23275494)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p10 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8801497 13932775) (.lf 10729444 17034255)) (.spT (.lf 8788610 13900661) (.lf 10713734 16997600))) (.lf 14603176 23189733)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p11 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8767175 13864740) (.lf 10687603 16954126)) (.spT (.lf 8745739 13835710) (.lf 10661472 16917542))) (.lf 14574682 23118498)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p12 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8737356 13796360) (.lf 10651253 16875238)) (.spT (.lf 8720258 13771119) (.lf 10630409 16843972))) (.lf 14532217 23047705)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p13 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8662069 13698036) (.lf 10609999 16806434)) (.spT (.lf 8603901 13662902) (.lf 10589417 16765270))) (.lf 14503862 22976816)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p14 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8586689 13627135) (.lf 10568233 16723297)) (.spT (.lf 8569836 13602099) (.lf 10547491 16692184))) (.lf 14461397 22906066)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_16_p15 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8594235 13570411) (.lf 10526910 16654467)) (.spT (.lf 8536294 13494033) (.lf 10506208 16613063))) (.lf 14433180 22835522)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_16 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9269152 14828191) (.lf 11192938 17888760)) (.spT (.lf 9246610 14792082) (.lf 11165718 17845208))) (.lf 15022331 24013358)) (.spT (.spC (.spT (.lf 9224069 14749028) (.lf 11138498 17794711)) (.spT (.lf 9206105 14711576) (.lf 11116807 17751328))) (.lf 14963821 23925594))) (.spC (.spT (.spC (.spT (.lf 9188107 14680402) (.lf 11095073 17714211)) (.spT (.lf 9165719 14639131) (.lf 11068038 17665548))) (.lf 14920010 23837958)) (.spT (.spC (.spT (.lf 9104671 14516425) (.lf 11046426 17623233)) (.spT (.lf 9082454 14475486) (.lf 11019470 17574713))) (.lf 14876342 23750621)))) (.spC (.spC (.spT (.spC (.spT (.lf 9065852 14440144) (.lf 10999327 17533705)) (.spT (.lf 9005416 14403542) (.lf 10978031 17491113))) (.lf 14847313 23670772)) (.spT (.spC (.spT (.lf 8986589 14369595) (.lf 10955080 17450712)) (.spT (.lf 8960184 14325000) (.lf 10922891 17397063))) (.lf 14803900 23591181))) (.spC (.spT (.spC (.spT (.lf 8944155 14290295) (.lf 10903351 17356862)) (.spT (.lf 8926787 14253906) (.lf 10882179 17314519))) (.lf 14760628 23504609)) (.spT (.spC (.spT (.lf 8900660 14220965) (.lf 10850329 17272620)) (.spT (.lf 8892002 14181714) (.lf 10839774 17230401))) (.lf 14717426 23418205))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8874815 14065712) (.lf 10818822 17193028)) (.spT (.lf 8853232 14031221) (.lf 10792512 17150931))) (.lf 14674690 23347078)) (.spT (.spC (.spT (.lf 8835958 13998822) (.lf 10771453 17112445)) (.spT (.lf 8818725 13962880) (.lf 10750446 17070430))) (.lf 14646056 23275494))) (.spC (.spT (.spC (.spT (.lf 8801497 13932775) (.lf 10729444 17034255)) (.spT (.lf 8788610 13900661) (.lf 10713734 16997600))) (.lf 14603176 23189733)) (.spT (.spC (.spT (.lf 8767175 13864740) (.lf 10687603 16954126)) (.spT (.lf 8745739 13835710) (.lf 10661472 16917542))) (.lf 14574682 23118498)))) (.spC (.spC (.spT (.spC (.spT (.lf 8737356 13796360) (.lf 10651253 16875238)) (.spT (.lf 8720258 13771119) (.lf 10630409 16843972))) (.lf 14532217 23047705)) (.spT (.spC (.spT (.lf 8662069 13698036) (.lf 10609999 16806434)) (.spT (.lf 8603901 13662902) (.lf 10589417 16765270))) (.lf 14503862 22976816))) (.spC (.spT (.spC (.spT (.lf 8586689 13627135) (.lf 10568233 16723297)) (.spT (.lf 8569836 13602099) (.lf 10547491 16692184))) (.lf 14461397 22906066)) (.spT (.spC (.spT (.lf 8594235 13570411) (.lf 10526910 16654467)) (.spT (.lf 8536294 13494033) (.lf 10506208 16613063))) (.lf 14433180 22835522)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) c4_B6_sub_16_p0 c4_B6_sub_16_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) c4_B6_sub_16_p2 c4_B6_sub_16_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) c4_B6_sub_16_p4 c4_B6_sub_16_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) c4_B6_sub_16_p6 c4_B6_sub_16_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) c4_B6_sub_16_p8 c4_B6_sub_16_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) c4_B6_sub_16_p10 c4_B6_sub_16_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) c4_B6_sub_16_p12 c4_B6_sub_16_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) c4_B6_sub_16_p14 c4_B6_sub_16_p15))))

private theorem c4_B6_sub_17_p0 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33070429 55380715) (.lf 33070429 55380715)) (.spC (.lf 32653440 54386357) (.lf 32653440 54386357))) (.spC (.spC (.lf 32272986 53499001) (.lf 32272986 53499001)) (.spC (.lf 31896990 52747009) (.lf 31896990 52747009)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_17_p1 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 31654655 52076727) (.lf 31654655 52076727)) (.spC (.lf 31378061 51431341) (.lf 31378061 51431341))) (.spC (.lf 31043337 50610136) (.lf 31043337 50610136))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_17_p2 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 30751000 49757728) (.lf 30751000 49757728)) (.spC (.lf 30452447 49011344) (.lf 30452447 49011344))) (.spC (.spC (.lf 30274935 48390226) (.lf 30274935 48390226)) (.spC (.lf 30098233 47874845) (.lf 30098233 47874845)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_17 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 33070429 55380715) (.lf 33070429 55380715)) (.spC (.lf 32653440 54386357) (.lf 32653440 54386357))) (.spC (.spC (.lf 32272986 53499001) (.lf 32272986 53499001)) (.spC (.lf 31896990 52747009) (.lf 31896990 52747009)))) (.spC (.spC (.spC (.lf 31654655 52076727) (.lf 31654655 52076727)) (.spC (.lf 31378061 51431341) (.lf 31378061 51431341))) (.spC (.lf 31043337 50610136) (.lf 31043337 50610136)))) (.spC (.spC (.spC (.lf 30751000 49757728) (.lf 30751000 49757728)) (.spC (.lf 30452447 49011344) (.lf 30452447 49011344))) (.spC (.spC (.lf 30274935 48390226) (.lf 30274935 48390226)) (.spC (.lf 30098233 47874845) (.lf 30098233 47874845))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B6_sub_17_p0 c4_B6_sub_17_p1) c4_B6_sub_17_p2)

private theorem c4_B6_sub_18_p0 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 54298328 91041304) (.lf 54298328 91041304)) (.spC (.lf 53771160 89354365) (.lf 53771160 89354365))) (.spC (.spC (.lf 53458792 88155619) (.lf 53458792 88155619)) (.spC (.lf 53302328 87242908) (.lf 53302328 87242908)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_18_p1 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 53251541 86548243) (.lf 53251541 86548243)) (.spC (.lf 53251541 85976205) (.lf 53251541 85976205))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_18_p2 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 53277517 85560381) (.lf 53277517 85560381)) (.spC (.lf 53355599 85196001) (.spC (.lf 53407704 85143896) (.lf 53407704 85143896)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_18 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 54298328 91041304) (.lf 54298328 91041304)) (.spC (.lf 53771160 89354365) (.lf 53771160 89354365))) (.spC (.spC (.lf 53458792 88155619) (.lf 53458792 88155619)) (.spC (.lf 53302328 87242908) (.lf 53302328 87242908)))) (.spC (.spC (.spC (.lf 53251541 86548243) (.lf 53251541 86548243)) (.spC (.lf 53251541 85976205) (.lf 53251541 85976205))) (.spC (.spC (.lf 53277517 85560381) (.lf 53277517 85560381)) (.spC (.lf 53355599 85196001) (.spC (.lf 53407704 85143896) (.lf 53407704 85143896)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B6_sub_18_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B6_sub_18_p1 c4_B6_sub_18_p2))

private theorem c4_B6_sub_19_p0 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 96845906 163698839) (.lf 96845906 163698839)) (.spC (.lf 96940574 162420814) (.lf 96940574 162420814))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_19_p1 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 97224117 161615854) (.lf 97224117 161615854)) (.spC (.lf 97604642 160949935) (.spT (.lf 82815981 136095646) (.lf 97699959 160902277)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_19_p2 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 83016578 135840322) (.lf 97936609 160707039)) (.spT (.lf 83219454 135635951) (.lf 98175945 160563437))) (.spC (.spT (.lf 83422766 135478965) (.lf 98415798 160467351)) (.spT (.lf 83626734 135321618) (.lf 98656423 160371101)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_19_p3 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 83871661 135586489) (.lf 98945369 160322831)) (.spT (.lf 84117619 135513948) (.lf 99235532 160322831))) (.spC (.spT (.lf 83975763 135052347) (.lf 99526831 160322831)) (.spT (.lf 84222027 135026885) (.lf 99818698 160371476)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_19 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 96845906 163698839) (.lf 96845906 163698839)) (.spC (.lf 96940574 162420814) (.lf 96940574 162420814))) (.spC (.spC (.lf 97224117 161615854) (.lf 97224117 161615854)) (.spC (.lf 97604642 160949935) (.spT (.lf 82815981 136095646) (.lf 97699959 160902277))))) (.spC (.spC (.spC (.spT (.lf 83016578 135840322) (.lf 97936609 160707039)) (.spT (.lf 83219454 135635951) (.lf 98175945 160563437))) (.spC (.spT (.lf 83422766 135478965) (.lf 98415798 160467351)) (.spT (.lf 83626734 135321618) (.lf 98656423 160371101)))) (.spC (.spC (.spT (.lf 83871661 135586489) (.lf 98945369 160322831)) (.spT (.lf 84117619 135513948) (.lf 99235532 160322831))) (.spC (.spT (.lf 83975763 135052347) (.lf 99526831 160322831)) (.spT (.lf 84222027 135026885) (.lf 99818698 160371476)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B6_sub_19_p0 c4_B6_sub_19_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B6_sub_19_p2 c4_B6_sub_19_p3))

private theorem c4_B6_sub_20_p0 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 153549683 261652898) (.lf 181146169 311185054)) (.spT (.lf 153890997 260602595) (.lf 182389329 310474677))) (.spC (.spT (.lf 155096388 260030697) (.lf 183817942 310293415)) (.spT (.lf 156312831 259726586) (.lf 185259651 310383522)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_20_p1 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 157539152 260411215) (.lf 186713069 310736222)) (.spT (.lf 158774753 260382613) (.lf 188177485 311102326))) (.spC (.spT (.lf 159357328 260604027) (.lf 189746399 311746611)) (.spT (.lf 160684655 261669157) (.lf 191326845 312490350)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_20 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 153549683 261652898) (.lf 181146169 311185054)) (.spT (.lf 153890997 260602595) (.lf 182389329 310474677))) (.spC (.spT (.lf 155096388 260030697) (.lf 183817942 310293415)) (.spT (.lf 156312831 259726586) (.lf 185259651 310383522)))) (.spC (.spC (.spT (.lf 157539152 260411215) (.lf 186713069 310736222)) (.spT (.lf 158774753 260382613) (.lf 188177485 311102326))) (.spC (.spT (.lf 159357328 260604027) (.lf 189746399 311746611)) (.spT (.lf 160684655 261669157) (.lf 191326845 312490350))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B6_sub_20_p0 c4_B6_sub_20_p1)

theorem c4_B6_sub_21 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 293633971 512862142) (.lf 348010632 613458966)) (.spT (.lf 299425568 512937219) (.lf 354874747 615518200))) (.spC (.spT (.lf 303918959 515100105) (.lf 361875597 618291193)) (.spT (.lf 309913416 517347329) (.lf 369013183 622573745)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_22 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 569002363 1032628932) (.lf 569002363 1032628932)) (.lf 674373171 1248639088)) (.spT (.lf 591671780 1045674342) (.lf 701240628 1262072817))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_23 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1091467333 2134564554) (.lf 1091467333 2134564554)) (.lf 1281723107 2585170334)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9269152 14828191) (.lf 11192938 17888760)) (.spT (.lf 9246610 14792082) (.lf 11165718 17845208))) (.lf 15022331 24013358)) (.spT (.spC (.spT (.lf 9224069 14749028) (.lf 11138498 17794711)) (.spT (.lf 9206105 14711576) (.lf 11116807 17751328))) (.lf 14963821 23925594))) (.spC (.spT (.spC (.spT (.lf 9188107 14680402) (.lf 11095073 17714211)) (.spT (.lf 9165719 14639131) (.lf 11068038 17665548))) (.lf 14920010 23837958)) (.spT (.spC (.spT (.lf 9104671 14516425) (.lf 11046426 17623233)) (.spT (.lf 9082454 14475486) (.lf 11019470 17574713))) (.lf 14876342 23750621)))) (.spC (.spC (.spT (.spC (.spT (.lf 9065852 14440144) (.lf 10999327 17533705)) (.spT (.lf 9005416 14403542) (.lf 10978031 17491113))) (.lf 14847313 23670772)) (.spT (.spC (.spT (.lf 8986589 14369595) (.lf 10955080 17450712)) (.spT (.lf 8960184 14325000) (.lf 10922891 17397063))) (.lf 14803900 23591181))) (.spC (.spT (.spC (.spT (.lf 8944155 14290295) (.lf 10903351 17356862)) (.spT (.lf 8926787 14253906) (.lf 10882179 17314519))) (.lf 14760628 23504609)) (.spT (.spC (.spT (.lf 8900660 14220965) (.lf 10850329 17272620)) (.spT (.lf 8892002 14181714) (.lf 10839774 17230401))) (.lf 14717426 23418205))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8874815 14065712) (.lf 10818822 17193028)) (.spT (.lf 8853232 14031221) (.lf 10792512 17150931))) (.lf 14674690 23347078)) (.spT (.spC (.spT (.lf 8835958 13998822) (.lf 10771453 17112445)) (.spT (.lf 8818725 13962880) (.lf 10750446 17070430))) (.lf 14646056 23275494))) (.spC (.spT (.spC (.spT (.lf 8801497 13932775) (.lf 10729444 17034255)) (.spT (.lf 8788610 13900661) (.lf 10713734 16997600))) (.lf 14603176 23189733)) (.spT (.spC (.spT (.lf 8767175 13864740) (.lf 10687603 16954126)) (.spT (.lf 8745739 13835710) (.lf 10661472 16917542))) (.lf 14574682 23118498)))) (.spC (.spC (.spT (.spC (.spT (.lf 8737356 13796360) (.lf 10651253 16875238)) (.spT (.lf 8720258 13771119) (.lf 10630409 16843972))) (.lf 14532217 23047705)) (.spT (.spC (.spT (.lf 8662069 13698036) (.lf 10609999 16806434)) (.spT (.lf 8603901 13662902) (.lf 10589417 16765270))) (.lf 14503862 22976816))) (.spC (.spT (.spC (.spT (.lf 8586689 13627135) (.lf 10568233 16723297)) (.spT (.lf 8569836 13602099) (.lf 10547491 16692184))) (.lf 14461397 22906066)) (.spT (.spC (.spT (.lf 8594235 13570411) (.lf 10526910 16654467)) (.spT (.lf 8536294 13494033) (.lf 10506208 16613063))) (.lf 14433180 22835522)))))) = true) ∧
    (evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 33070429 55380715) (.lf 33070429 55380715)) (.spC (.lf 32653440 54386357) (.lf 32653440 54386357))) (.spC (.spC (.lf 32272986 53499001) (.lf 32272986 53499001)) (.spC (.lf 31896990 52747009) (.lf 31896990 52747009)))) (.spC (.spC (.spC (.lf 31654655 52076727) (.lf 31654655 52076727)) (.spC (.lf 31378061 51431341) (.lf 31378061 51431341))) (.spC (.lf 31043337 50610136) (.lf 31043337 50610136)))) (.spC (.spC (.spC (.lf 30751000 49757728) (.lf 30751000 49757728)) (.spC (.lf 30452447 49011344) (.lf 30452447 49011344))) (.spC (.spC (.lf 30274935 48390226) (.lf 30274935 48390226)) (.spC (.lf 30098233 47874845) (.lf 30098233 47874845))))) = true) ∧
    (evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 54298328 91041304) (.lf 54298328 91041304)) (.spC (.lf 53771160 89354365) (.lf 53771160 89354365))) (.spC (.spC (.lf 53458792 88155619) (.lf 53458792 88155619)) (.spC (.lf 53302328 87242908) (.lf 53302328 87242908)))) (.spC (.spC (.spC (.lf 53251541 86548243) (.lf 53251541 86548243)) (.spC (.lf 53251541 85976205) (.lf 53251541 85976205))) (.spC (.spC (.lf 53277517 85560381) (.lf 53277517 85560381)) (.spC (.lf 53355599 85196001) (.spC (.lf 53407704 85143896) (.lf 53407704 85143896)))))) = true) ∧
    (evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 96845906 163698839) (.lf 96845906 163698839)) (.spC (.lf 96940574 162420814) (.lf 96940574 162420814))) (.spC (.spC (.lf 97224117 161615854) (.lf 97224117 161615854)) (.spC (.lf 97604642 160949935) (.spT (.lf 82815981 136095646) (.lf 97699959 160902277))))) (.spC (.spC (.spC (.spT (.lf 83016578 135840322) (.lf 97936609 160707039)) (.spT (.lf 83219454 135635951) (.lf 98175945 160563437))) (.spC (.spT (.lf 83422766 135478965) (.lf 98415798 160467351)) (.spT (.lf 83626734 135321618) (.lf 98656423 160371101)))) (.spC (.spC (.spT (.lf 83871661 135586489) (.lf 98945369 160322831)) (.spT (.lf 84117619 135513948) (.lf 99235532 160322831))) (.spC (.spT (.lf 83975763 135052347) (.lf 99526831 160322831)) (.spT (.lf 84222027 135026885) (.lf 99818698 160371476)))))) = true) ∧
    (evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 153549683 261652898) (.lf 181146169 311185054)) (.spT (.lf 153890997 260602595) (.lf 182389329 310474677))) (.spC (.spT (.lf 155096388 260030697) (.lf 183817942 310293415)) (.spT (.lf 156312831 259726586) (.lf 185259651 310383522)))) (.spC (.spC (.spT (.lf 157539152 260411215) (.lf 186713069 310736222)) (.spT (.lf 158774753 260382613) (.lf 188177485 311102326))) (.spC (.spT (.lf 159357328 260604027) (.lf 189746399 311746611)) (.spT (.lf 160684655 261669157) (.lf 191326845 312490350))))) = true) ∧
    (evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 293633971 512862142) (.lf 348010632 613458966)) (.spT (.lf 299425568 512937219) (.lf 354874747 615518200))) (.spC (.spT (.lf 303918959 515100105) (.lf 361875597 618291193)) (.spT (.lf 309913416 517347329) (.lf 369013183 622573745)))) = true) ∧
    (evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 569002363 1032628932) (.lf 569002363 1032628932)) (.lf 674373171 1248639088)) (.spT (.lf 591671780 1045674342) (.lf 701240628 1262072817))) = true) ∧
    (evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1091467333 2134564554) (.lf 1091467333 2134564554)) (.lf 1281723107 2585170334)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) :=
  ⟨c4_B6_sub_16, c4_B6_sub_17, c4_B6_sub_18, c4_B6_sub_19, c4_B6_sub_20, c4_B6_sub_21, c4_B6_sub_22, c4_B6_sub_23, c4_B6_bot_s0_3⟩
