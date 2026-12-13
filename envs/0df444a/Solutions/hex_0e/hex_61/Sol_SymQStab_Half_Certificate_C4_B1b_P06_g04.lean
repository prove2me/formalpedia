-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P06_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:01.490204+00:00
-- url     : https://prove2.me/submissions/edee5be2-b6e0-4a87-9e7b-13e00ec33009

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_122_p0 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14401437 14401437) (.lf 15264300 16062690)) (.spT (.lf 14385299 14385299) (.lf 15249408 16040352))) (.lf 21023799 21023799)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_122_p1 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14369243 14369243) (.lf 15234603 16025818)) (.spT (.lf 14353266 14353266) (.lf 15227172 16010955))) (.lf 20997805 20997805)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_122_p2 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26328152 26328152) (.lf 28117941 29607153)) (.spT (.lf 26307052 26307052) (.lf 28104191 29579654))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_122_p3 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14337370 14337370) (.lf 15212280 15991467)) (.spT (.lf 14321553 14321553) (.lf 15197424 15984039))) (.lf 20972171 20972171)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_122_p4 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14305814 14305814) (.lf 15179780 15959516)) (.spT (.lf 14290154 14290154) (.lf 15172393 15952129))) (.lf 20946895 20946895)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_122_p5 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26286347 26286347) (.lf 28090522 29570663)) (.spT (.lf 26266032 26266032) (.lf 28076792 29543204))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_122_p6 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14274572 14274572) (.lf 15153002 15929291)) (.spT (.lf 14259067 14259067) (.lf 15145599 15921889))) (.lf 20921973 20921973)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_122_p7 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14243639 14243639) (.lf 15127986 15897387)) (.spT (.lf 14228287 14228287) (.lf 15105902 15875303))) (.lf 20897399 20897399)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_122_p8 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26246103 26246103) (.lf 28049353 29517883)) (.spT (.lf 26226556 26226556) (.lf 28049353 29490464))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_122_p9 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14213011 14213011) (.lf 15091150 15865844)) (.spT (.lf 14197811 14197811) (.lf 15091150 15851135))) (.lf 20873171 20873171)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_122_p10 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14182687 14182687) (.lf 15071805 15832059)) (.spT (.lf 14167636 14167636) (.lf 15057057 15817312))) (.lf 20849284 20849284)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_122_p11 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26207386 26207386) (.lf 28021988 29465716)) (.spT (.lf 26188590 26188590) (.lf 28021988 29465716))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_122 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14401437 14401437) (.lf 15264300 16062690)) (.spT (.lf 14385299 14385299) (.lf 15249408 16040352))) (.lf 21023799 21023799)) (.spT (.spC (.spT (.lf 14369243 14369243) (.lf 15234603 16025818)) (.spT (.lf 14353266 14353266) (.lf 15227172 16010955))) (.lf 20997805 20997805))) (.spC (.spT (.lf 26328152 26328152) (.lf 28117941 29607153)) (.spT (.lf 26307052 26307052) (.lf 28104191 29579654)))) (.spT (.spC (.spT (.spC (.spT (.lf 14337370 14337370) (.lf 15212280 15991467)) (.spT (.lf 14321553 14321553) (.lf 15197424 15984039))) (.lf 20972171 20972171)) (.spT (.spC (.spT (.lf 14305814 14305814) (.lf 15179780 15959516)) (.spT (.lf 14290154 14290154) (.lf 15172393 15952129))) (.lf 20946895 20946895))) (.spC (.spT (.lf 26286347 26286347) (.lf 28090522 29570663)) (.spT (.lf 26266032 26266032) (.lf 28076792 29543204))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14274572 14274572) (.lf 15153002 15929291)) (.spT (.lf 14259067 14259067) (.lf 15145599 15921889))) (.lf 20921973 20921973)) (.spT (.spC (.spT (.lf 14243639 14243639) (.lf 15127986 15897387)) (.spT (.lf 14228287 14228287) (.lf 15105902 15875303))) (.lf 20897399 20897399))) (.spC (.spT (.lf 26246103 26246103) (.lf 28049353 29517883)) (.spT (.lf 26226556 26226556) (.lf 28049353 29490464)))) (.spT (.spC (.spT (.spC (.spT (.lf 14213011 14213011) (.lf 15091150 15865844)) (.spT (.lf 14197811 14197811) (.lf 15091150 15851135))) (.lf 20873171 20873171)) (.spT (.spC (.spT (.lf 14182687 14182687) (.lf 15071805 15832059)) (.spT (.lf 14167636 14167636) (.lf 15057057 15817312))) (.lf 20849284 20849284))) (.spC (.spT (.lf 26207386 26207386) (.lf 28021988 29465716)) (.spT (.lf 26188590 26188590) (.lf 28021988 29465716)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩) (by decide +kernel) c4_B1b_sub_122_p0 c4_B1b_sub_122_p1) c4_B1b_sub_122_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩) (by decide +kernel) c4_B1b_sub_122_p3 c4_B1b_sub_122_p4) c4_B1b_sub_122_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩) (by decide +kernel) c4_B1b_sub_122_p6 c4_B1b_sub_122_p7) c4_B1b_sub_122_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩) (by decide +kernel) c4_B1b_sub_122_p9 c4_B1b_sub_122_p10) c4_B1b_sub_122_p11)))

private theorem c4_B1b_sub_123_p0 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14152660 14152660) (.lf 15047020 15803908)) (.spT (.lf 14137758 14137758) (.lf 15032347 15789235))) (.lf 20825735 20825735)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_123_p1 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14122930 14122930) (.lf 15024953 15774775)) (.spT (.lf 14108174 14108174) (.lf 15010309 15760130))) (.lf 20802519 20802519)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_123_p2 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26170163 26170163) (.lf 28008292 29440451)) (.spT (.lf 26152101 26152101) (.lf 27980967 29413126))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_123_p3 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14093490 14093490) (.lf 14995676 15745168)) (.spT (.lf 14078879 14078879) (.lf 14981046 15723223))) (.lf 20779634 20779634)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_123_p4 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14064340 14064340) (.lf 14973677 15716056)) (.spT (.lf 14049871 14049871) (.lf 14959068 15694143))) (.lf 20757075 20757075)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_123_p5 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26134401 26134401) (.lf 27980947 29401576)) (.spT (.lf 26117059 26117059) (.lf 27967304 29387933))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_123_p6 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14035474 14035474) (.lf 14944456 15680648)) (.spT (.lf 14021147 14021147) (.lf 14929869 15666061))) (.lf 20734840 20734840)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_123_p7 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14006890 14006890) (.lf 14922533 15651565)) (.spT (.lf 13992703 13992703) (.lf 14907960 15636993))) (.lf 20712924 20712924)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_123_p8 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26100070 26100070) (.lf 27953595 29362700)) (.spT (.lf 26083432 26083432) (.lf 27953595 29362700))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_123_p9 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13978585 13978585) (.lf 14893409 15619211)) (.spT (.lf 13964535 13964535) (.lf 14886133 15611935))) (.lf 20691324 20691324)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_123_p10 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13950555 13950555) (.lf 14866437 15599602)) (.spT (.lf 13936642 13936642) (.lf 14859185 15577846))) (.lf 20670036 20670036)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_123_p11 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26067141 26067141) (.lf 27939872 29337476)) (.spT (.lf 26051193 26051193) (.lf 27939872 29310271))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_123 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14152660 14152660) (.lf 15047020 15803908)) (.spT (.lf 14137758 14137758) (.lf 15032347 15789235))) (.lf 20825735 20825735)) (.spT (.spC (.spT (.lf 14122930 14122930) (.lf 15024953 15774775)) (.spT (.lf 14108174 14108174) (.lf 15010309 15760130))) (.lf 20802519 20802519))) (.spC (.spT (.lf 26170163 26170163) (.lf 28008292 29440451)) (.spT (.lf 26152101 26152101) (.lf 27980967 29413126)))) (.spT (.spC (.spT (.spC (.spT (.lf 14093490 14093490) (.lf 14995676 15745168)) (.spT (.lf 14078879 14078879) (.lf 14981046 15723223))) (.lf 20779634 20779634)) (.spT (.spC (.spT (.lf 14064340 14064340) (.lf 14973677 15716056)) (.spT (.lf 14049871 14049871) (.lf 14959068 15694143))) (.lf 20757075 20757075))) (.spC (.spT (.lf 26134401 26134401) (.lf 27980947 29401576)) (.spT (.lf 26117059 26117059) (.lf 27967304 29387933))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14035474 14035474) (.lf 14944456 15680648)) (.spT (.lf 14021147 14021147) (.lf 14929869 15666061))) (.lf 20734840 20734840)) (.spT (.spC (.spT (.lf 14006890 14006890) (.lf 14922533 15651565)) (.spT (.lf 13992703 13992703) (.lf 14907960 15636993))) (.lf 20712924 20712924))) (.spC (.spT (.lf 26100070 26100070) (.lf 27953595 29362700)) (.spT (.lf 26083432 26083432) (.lf 27953595 29362700)))) (.spT (.spC (.spT (.spC (.spT (.lf 13978585 13978585) (.lf 14893409 15619211)) (.spT (.lf 13964535 13964535) (.lf 14886133 15611935))) (.lf 20691324 20691324)) (.spT (.spC (.spT (.lf 13950555 13950555) (.lf 14866437 15599602)) (.spT (.lf 13936642 13936642) (.lf 14859185 15577846))) (.lf 20670036 20670036))) (.spC (.spT (.lf 26067141 26067141) (.lf 27939872 29337476)) (.spT (.lf 26051193 26051193) (.lf 27939872 29310271)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩) (by decide +kernel) c4_B1b_sub_123_p0 c4_B1b_sub_123_p1) c4_B1b_sub_123_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩) (by decide +kernel) c4_B1b_sub_123_p3 c4_B1b_sub_123_p4) c4_B1b_sub_123_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩) (by decide +kernel) c4_B1b_sub_123_p6 c4_B1b_sub_123_p7) c4_B1b_sub_123_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩) (by decide +kernel) c4_B1b_sub_123_p9 c4_B1b_sub_123_p10) c4_B1b_sub_123_p11)))

private theorem c4_B1b_sub_124_p0 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13922797 13922797) (.lf 14849472 15560472)) (.spT (.lf 13909019 13909019) (.lf 14834984 15553228))) (.lf 20649058 20649058)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_124_p1 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13895309 13895309) (.lf 14827730 15538930)) (.spT (.lf 13881665 13881665) (.lf 14813264 15524464))) (.lf 20628386 20628386)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_124_p2 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26035585 26035585) (.lf 27919788 29298749)) (.spT (.lf 26020313 26020313) (.lf 27906162 29285122))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_124_p3 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13868087 13868087) (.lf 14798805 15511226)) (.spT (.lf 13854574 13854574) (.lf 14791579 15496774))) (.lf 20608018 20608018)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_124_p4 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13841128 13841128) (.lf 14771931 15484497)) (.spT (.lf 13827746 13827746) (.lf 14764732 15470099))) (.lf 20587948 20587948)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_124_p5 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26005374 26005374) (.lf 27892536 29262713)) (.spT (.lf 25990764 25990764) (.lf 27892536 29249100))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_124_p6 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13814429 13814429) (.lf 14757554 15462130)) (.spT (.lf 13801177 13801177) (.lf 14743171 15447746))) (.lf 20568176 20568176)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_124_p7 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13787988 13787988) (.lf 14728745 15433439)) (.spT (.lf 13774864 13774864) (.lf 14721560 15411885))) (.lf 20548697 20548697)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_124_p8 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25976481 25976481) (.lf 27878943 29235135)) (.spT (.lf 25962521 25962521) (.lf 27865351 29221542))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_124_p9 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13761802 13761802) (.lf 14711369 15404105)) (.spT (.lf 13748804 13748804) (.lf 14697016 15389752))) (.lf 20529509 20529509)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_124_p10 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13735868 13735868) (.lf 14689861 15375619)) (.spT (.lf 13722994 13722994) (.lf 14675529 15361287))) (.lf 20510609 20510609)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_124_p11 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25948880 25948880) (.lf 27872036 29205886)) (.spT (.lf 25935557 25935557) (.lf 27858413 29192263))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_124 :
    evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13922797 13922797) (.lf 14849472 15560472)) (.spT (.lf 13909019 13909019) (.lf 14834984 15553228))) (.lf 20649058 20649058)) (.spT (.spC (.spT (.lf 13895309 13895309) (.lf 14827730 15538930)) (.spT (.lf 13881665 13881665) (.lf 14813264 15524464))) (.lf 20628386 20628386))) (.spC (.spT (.lf 26035585 26035585) (.lf 27919788 29298749)) (.spT (.lf 26020313 26020313) (.lf 27906162 29285122)))) (.spT (.spC (.spT (.spC (.spT (.lf 13868087 13868087) (.lf 14798805 15511226)) (.spT (.lf 13854574 13854574) (.lf 14791579 15496774))) (.lf 20608018 20608018)) (.spT (.spC (.spT (.lf 13841128 13841128) (.lf 14771931 15484497)) (.spT (.lf 13827746 13827746) (.lf 14764732 15470099))) (.lf 20587948 20587948))) (.spC (.spT (.lf 26005374 26005374) (.lf 27892536 29262713)) (.spT (.lf 25990764 25990764) (.lf 27892536 29249100))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13814429 13814429) (.lf 14757554 15462130)) (.spT (.lf 13801177 13801177) (.lf 14743171 15447746))) (.lf 20568176 20568176)) (.spT (.spC (.spT (.lf 13787988 13787988) (.lf 14728745 15433439)) (.spT (.lf 13774864 13774864) (.lf 14721560 15411885))) (.lf 20548697 20548697))) (.spC (.spT (.lf 25976481 25976481) (.lf 27878943 29235135)) (.spT (.lf 25962521 25962521) (.lf 27865351 29221542)))) (.spT (.spC (.spT (.spC (.spT (.lf 13761802 13761802) (.lf 14711369 15404105)) (.spT (.lf 13748804 13748804) (.lf 14697016 15389752))) (.lf 20529509 20529509)) (.spT (.spC (.spT (.lf 13735868 13735868) (.lf 14689861 15375619)) (.spT (.lf 13722994 13722994) (.lf 14675529 15361287))) (.lf 20510609 20510609))) (.spC (.spT (.lf 25948880 25948880) (.lf 27872036 29205886)) (.spT (.lf 25935557 25935557) (.lf 27858413 29192263)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩) (by decide +kernel) c4_B1b_sub_124_p0 c4_B1b_sub_124_p1) c4_B1b_sub_124_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩) (by decide +kernel) c4_B1b_sub_124_p3 c4_B1b_sub_124_p4) c4_B1b_sub_124_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩) (by decide +kernel) c4_B1b_sub_124_p6 c4_B1b_sub_124_p7) c4_B1b_sub_124_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩) (by decide +kernel) c4_B1b_sub_124_p9 c4_B1b_sub_124_p10) c4_B1b_sub_124_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14401437 14401437) (.lf 15264300 16062690)) (.spT (.lf 14385299 14385299) (.lf 15249408 16040352))) (.lf 21023799 21023799)) (.spT (.spC (.spT (.lf 14369243 14369243) (.lf 15234603 16025818)) (.spT (.lf 14353266 14353266) (.lf 15227172 16010955))) (.lf 20997805 20997805))) (.spC (.spT (.lf 26328152 26328152) (.lf 28117941 29607153)) (.spT (.lf 26307052 26307052) (.lf 28104191 29579654)))) (.spT (.spC (.spT (.spC (.spT (.lf 14337370 14337370) (.lf 15212280 15991467)) (.spT (.lf 14321553 14321553) (.lf 15197424 15984039))) (.lf 20972171 20972171)) (.spT (.spC (.spT (.lf 14305814 14305814) (.lf 15179780 15959516)) (.spT (.lf 14290154 14290154) (.lf 15172393 15952129))) (.lf 20946895 20946895))) (.spC (.spT (.lf 26286347 26286347) (.lf 28090522 29570663)) (.spT (.lf 26266032 26266032) (.lf 28076792 29543204))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14274572 14274572) (.lf 15153002 15929291)) (.spT (.lf 14259067 14259067) (.lf 15145599 15921889))) (.lf 20921973 20921973)) (.spT (.spC (.spT (.lf 14243639 14243639) (.lf 15127986 15897387)) (.spT (.lf 14228287 14228287) (.lf 15105902 15875303))) (.lf 20897399 20897399))) (.spC (.spT (.lf 26246103 26246103) (.lf 28049353 29517883)) (.spT (.lf 26226556 26226556) (.lf 28049353 29490464)))) (.spT (.spC (.spT (.spC (.spT (.lf 14213011 14213011) (.lf 15091150 15865844)) (.spT (.lf 14197811 14197811) (.lf 15091150 15851135))) (.lf 20873171 20873171)) (.spT (.spC (.spT (.lf 14182687 14182687) (.lf 15071805 15832059)) (.spT (.lf 14167636 14167636) (.lf 15057057 15817312))) (.lf 20849284 20849284))) (.spC (.spT (.lf 26207386 26207386) (.lf 28021988 29465716)) (.spT (.lf 26188590 26188590) (.lf 28021988 29465716)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14152660 14152660) (.lf 15047020 15803908)) (.spT (.lf 14137758 14137758) (.lf 15032347 15789235))) (.lf 20825735 20825735)) (.spT (.spC (.spT (.lf 14122930 14122930) (.lf 15024953 15774775)) (.spT (.lf 14108174 14108174) (.lf 15010309 15760130))) (.lf 20802519 20802519))) (.spC (.spT (.lf 26170163 26170163) (.lf 28008292 29440451)) (.spT (.lf 26152101 26152101) (.lf 27980967 29413126)))) (.spT (.spC (.spT (.spC (.spT (.lf 14093490 14093490) (.lf 14995676 15745168)) (.spT (.lf 14078879 14078879) (.lf 14981046 15723223))) (.lf 20779634 20779634)) (.spT (.spC (.spT (.lf 14064340 14064340) (.lf 14973677 15716056)) (.spT (.lf 14049871 14049871) (.lf 14959068 15694143))) (.lf 20757075 20757075))) (.spC (.spT (.lf 26134401 26134401) (.lf 27980947 29401576)) (.spT (.lf 26117059 26117059) (.lf 27967304 29387933))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14035474 14035474) (.lf 14944456 15680648)) (.spT (.lf 14021147 14021147) (.lf 14929869 15666061))) (.lf 20734840 20734840)) (.spT (.spC (.spT (.lf 14006890 14006890) (.lf 14922533 15651565)) (.spT (.lf 13992703 13992703) (.lf 14907960 15636993))) (.lf 20712924 20712924))) (.spC (.spT (.lf 26100070 26100070) (.lf 27953595 29362700)) (.spT (.lf 26083432 26083432) (.lf 27953595 29362700)))) (.spT (.spC (.spT (.spC (.spT (.lf 13978585 13978585) (.lf 14893409 15619211)) (.spT (.lf 13964535 13964535) (.lf 14886133 15611935))) (.lf 20691324 20691324)) (.spT (.spC (.spT (.lf 13950555 13950555) (.lf 14866437 15599602)) (.spT (.lf 13936642 13936642) (.lf 14859185 15577846))) (.lf 20670036 20670036))) (.spC (.spT (.lf 26067141 26067141) (.lf 27939872 29337476)) (.spT (.lf 26051193 26051193) (.lf 27939872 29310271)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13922797 13922797) (.lf 14849472 15560472)) (.spT (.lf 13909019 13909019) (.lf 14834984 15553228))) (.lf 20649058 20649058)) (.spT (.spC (.spT (.lf 13895309 13895309) (.lf 14827730 15538930)) (.spT (.lf 13881665 13881665) (.lf 14813264 15524464))) (.lf 20628386 20628386))) (.spC (.spT (.lf 26035585 26035585) (.lf 27919788 29298749)) (.spT (.lf 26020313 26020313) (.lf 27906162 29285122)))) (.spT (.spC (.spT (.spC (.spT (.lf 13868087 13868087) (.lf 14798805 15511226)) (.spT (.lf 13854574 13854574) (.lf 14791579 15496774))) (.lf 20608018 20608018)) (.spT (.spC (.spT (.lf 13841128 13841128) (.lf 14771931 15484497)) (.spT (.lf 13827746 13827746) (.lf 14764732 15470099))) (.lf 20587948 20587948))) (.spC (.spT (.lf 26005374 26005374) (.lf 27892536 29262713)) (.spT (.lf 25990764 25990764) (.lf 27892536 29249100))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13814429 13814429) (.lf 14757554 15462130)) (.spT (.lf 13801177 13801177) (.lf 14743171 15447746))) (.lf 20568176 20568176)) (.spT (.spC (.spT (.lf 13787988 13787988) (.lf 14728745 15433439)) (.spT (.lf 13774864 13774864) (.lf 14721560 15411885))) (.lf 20548697 20548697))) (.spC (.spT (.lf 25976481 25976481) (.lf 27878943 29235135)) (.spT (.lf 25962521 25962521) (.lf 27865351 29221542)))) (.spT (.spC (.spT (.spC (.spT (.lf 13761802 13761802) (.lf 14711369 15404105)) (.spT (.lf 13748804 13748804) (.lf 14697016 15389752))) (.lf 20529509 20529509)) (.spT (.spC (.spT (.lf 13735868 13735868) (.lf 14689861 15375619)) (.spT (.lf 13722994 13722994) (.lf 14675529 15361287))) (.lf 20510609 20510609))) (.spC (.spT (.lf 25948880 25948880) (.lf 27872036 29205886)) (.spT (.lf 25935557 25935557) (.lf 27858413 29192263)))))) = true) :=
  ⟨c4_B1b_sub_122, c4_B1b_sub_123, c4_B1b_sub_124⟩
