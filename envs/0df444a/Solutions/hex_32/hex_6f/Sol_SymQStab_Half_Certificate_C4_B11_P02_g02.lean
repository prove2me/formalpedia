-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:21:18.745685+00:00
-- url     : https://prove2.me/submissions/90e731ea-951e-4cee-9f3b-da28aa3f629f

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

private theorem c4_B11_sub_71_p0 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 14376631 20161230) (.lf 16541202 23230398)) (.spT (.lf 14344324 20128986) (.lf 16541202 23198154))) (.lf 20922244 29361079)) (.spT (.spT (.lf 14309375 20062091) (.lf 16500901 23091554)) (.lf 20912033 29299813))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p1 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14309348 20036552) (.lf 16500869 23066008)) (.spT (.lf 14281454 19954002) (.lf 16468704 23009719))) (.lf 20871229 29197823)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p2 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14228450 19866505) (.lf 16444619 22949871)) (.spT (.lf 14214548 19805249) (.lf 16428552 22885603))) (.lf 20850886 29075710)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p3 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14161709 19747888) (.lf 16404514 22823734)) (.spT (.lf 14166000 19689758) (.lf 16372443 22759591))) (.lf 20810202 28953656)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p4 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14120287 19625420) (.lf 16356532 22692270)) (.spT (.lf 14106457 19580364) (.lf 16340512 22644210))) (.lf 20789978 28832255)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p5 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14078932 19524685) (.lf 16308628 22582553)) (.spT (.lf 14065130 19463728) (.lf 16292639 22518598))) (.lf 20749412 28710557)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p6 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14062480 19380699) (.lf 16289569 22466809)) (.spT (.lf 14035174 19323431) (.lf 16257939 22403548))) (.lf 25101752 34743134)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p7 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14007788 19267521) (.lf 16226216 22341629)) (.spT (.lf 13994162 19223159) (.lf 16210432 22294276))) (.lf 25214404 34609785)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p8 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13948879 19163029) (.lf 16194616 22231149)) (.spT (.lf 13903697 19087110) (.lf 16178848 22183843))) (.lf 25189803 34503105)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p9 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13883363 19036233) (.lf 16155187 22128437)) (.spT (.lf 13876594 18982604) (.lf 16147310 22073300))) (.lf 25165228 34396296)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p10 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13856254 18929365) (.lf 16123641 22015531)) (.spT (.lf 13835967 18878801) (.lf 16100034 21960448))) (.lf 25140604 34279256)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p11 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13822468 18826532) (.lf 16084327 21905173)) (.spT (.lf 13808957 18798097) (.lf 16068604 21873728))) (.lf 25116077 34172656)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p12 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13795498 18732223) (.lf 16052943 21804857)) (.spT (.lf 13781999 18688108) (.lf 16037235 21757735))) (.lf 25091597 34076091)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p13 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13768553 18643804) (.lf 16021589 21710437)) (.spT (.lf 13755068 18599732) (.lf 16005897 21663360))) (.lf 25067118 33969698)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p14 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13679173 18485040) (.lf 15990266 21608139)) (.spT (.lf 13652351 18451972) (.lf 15958913 21568947))) (.lf 25042638 33863267)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_71_p15 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13697529 18450476) (.lf 15938943 21501289)) (.spT (.lf 13635267 18349453) (.lf 15938943 21462527))) (.lf 25178555 33917352)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_71 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14376631 20161230) (.lf 16541202 23230398)) (.spT (.lf 14344324 20128986) (.lf 16541202 23198154))) (.lf 20922244 29361079)) (.spT (.spT (.lf 14309375 20062091) (.lf 16500901 23091554)) (.lf 20912033 29299813))) (.spT (.spC (.spT (.lf 14309348 20036552) (.lf 16500869 23066008)) (.spT (.lf 14281454 19954002) (.lf 16468704 23009719))) (.lf 20871229 29197823))) (.spC (.spT (.spC (.spT (.lf 14228450 19866505) (.lf 16444619 22949871)) (.spT (.lf 14214548 19805249) (.lf 16428552 22885603))) (.lf 20850886 29075710)) (.spT (.spC (.spT (.lf 14161709 19747888) (.lf 16404514 22823734)) (.spT (.lf 14166000 19689758) (.lf 16372443 22759591))) (.lf 20810202 28953656)))) (.spC (.spC (.spT (.spC (.spT (.lf 14120287 19625420) (.lf 16356532 22692270)) (.spT (.lf 14106457 19580364) (.lf 16340512 22644210))) (.lf 20789978 28832255)) (.spT (.spC (.spT (.lf 14078932 19524685) (.lf 16308628 22582553)) (.spT (.lf 14065130 19463728) (.lf 16292639 22518598))) (.lf 20749412 28710557))) (.spC (.spT (.spC (.spT (.lf 14062480 19380699) (.lf 16289569 22466809)) (.spT (.lf 14035174 19323431) (.lf 16257939 22403548))) (.lf 25101752 34743134)) (.spT (.spC (.spT (.lf 14007788 19267521) (.lf 16226216 22341629)) (.spT (.lf 13994162 19223159) (.lf 16210432 22294276))) (.lf 25214404 34609785))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13948879 19163029) (.lf 16194616 22231149)) (.spT (.lf 13903697 19087110) (.lf 16178848 22183843))) (.lf 25189803 34503105)) (.spT (.spC (.spT (.lf 13883363 19036233) (.lf 16155187 22128437)) (.spT (.lf 13876594 18982604) (.lf 16147310 22073300))) (.lf 25165228 34396296))) (.spC (.spT (.spC (.spT (.lf 13856254 18929365) (.lf 16123641 22015531)) (.spT (.lf 13835967 18878801) (.lf 16100034 21960448))) (.lf 25140604 34279256)) (.spT (.spC (.spT (.lf 13822468 18826532) (.lf 16084327 21905173)) (.spT (.lf 13808957 18798097) (.lf 16068604 21873728))) (.lf 25116077 34172656)))) (.spC (.spC (.spT (.spC (.spT (.lf 13795498 18732223) (.lf 16052943 21804857)) (.spT (.lf 13781999 18688108) (.lf 16037235 21757735))) (.lf 25091597 34076091)) (.spT (.spC (.spT (.lf 13768553 18643804) (.lf 16021589 21710437)) (.spT (.lf 13755068 18599732) (.lf 16005897 21663360))) (.lf 25067118 33969698))) (.spC (.spT (.spC (.spT (.lf 13679173 18485040) (.lf 15990266 21608139)) (.spT (.lf 13652351 18451972) (.lf 15958913 21568947))) (.lf 25042638 33863267)) (.spT (.spC (.spT (.lf 13697529 18450476) (.lf 15938943 21501289)) (.spT (.lf 13635267 18349453) (.lf 15938943 21462527))) (.lf 25178555 33917352)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B11_sub_71_p0 c4_B11_sub_71_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B11_sub_71_p2 c4_B11_sub_71_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B11_sub_71_p4 c4_B11_sub_71_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B11_sub_71_p6 c4_B11_sub_71_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B11_sub_71_p8 c4_B11_sub_71_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B11_sub_71_p10 c4_B11_sub_71_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B11_sub_71_p12 c4_B11_sub_71_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B11_sub_71_p14 c4_B11_sub_71_p15))))

private theorem c4_B11_sub_72_p0 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13560111 18303151) (.lf 15923800 21413268)) (.spT (.lf 13546920 18259706) (.lf 15908310 21366798))) (.lf 24994414 33672804)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p1 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13540305 18226052) (.lf 15900542 21331626)) (.spT (.lf 13527121 18182628) (.lf 15885060 21285179))) (.lf 25142352 33729836)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p2 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13520522 18122628) (.lf 15877311 21223665)) (.spT (.lf 13500756 18088474) (.lf 15854098 21184978))) (.lf 25130087 33646777)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p3 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13487581 18053206) (.lf 15838627 21146688)) (.spT (.lf 13474409 18009825) (.lf 15823160 21100286))) (.lf 25117823 33563737)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p4 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13467837 17966100) (.lf 15815441 21055053)) (.spT (.lf 13461257 17928978) (.lf 15807715 21016423))) (.lf 25093306 33467708)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p5 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13441532 17892817) (.lf 15784552 20975738)) (.spT (.lf 13441532 17846483) (.lf 15784552 20929403))) (.lf 25081053 33224998)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p6 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13422933 17811435) (.lf 15762710 20890089)) (.spT (.lf 13416423 17767062) (.lf 15755066 20844223))) (.lf 25240805 33304874)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p7 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13403369 17733802) (.lf 15739736 20807969)) (.spT (.lf 13403369 17687958) (.lf 15739736 20762125))) (.lf 25228486 33231975)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p8 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13335397 17597273) (.lf 15732081 20731399)) (.spT (.lf 13370837 17557537) (.lf 15701533 20685577))) (.lf 25216216 33149362)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p9 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13303007 17512883) (.lf 15693870 20639396)) (.spT (.lf 13357811 17483870) (.lf 15686237 20608863))) (.lf 25203909 33066566)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p10 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13290066 17446135) (.lf 15678604 20569606)) (.spT (.lf 13277126 17411010) (.lf 15663337 20531440))) (.lf 25203909 32996776)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p11 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13270643 17376311) (.lf 15655689 20495218)) (.spT (.lf 13257708 17341204) (.lf 15640430 20457071))) (.lf 25191603 32923949)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p12 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13257712 17302018) (.lf 15640434 20417885)) (.spT (.lf 13251244 17273020) (.lf 15632804 20387367))) (.lf 25191609 32854249)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p13 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13238310 17239158) (.lf 15617545 20350466)) (.spT (.lf 13231843 17202530) (.lf 15609916 20312318))) (.lf 25191609 32794459)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p14 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13218909 17166333) (.lf 15594657 20273081)) (.spT (.lf 13218909 17135815) (.lf 15594657 20242563))) (.lf 25191609 32724704)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_72_p15 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13154905 17073083) (.lf 15590998 20209554)) (.spT (.lf 13142096 17038185) (.lf 15575817 20171601))) (.lf 25191609 32664913)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_72 :
    evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13560111 18303151) (.lf 15923800 21413268)) (.spT (.lf 13546920 18259706) (.lf 15908310 21366798))) (.lf 24994414 33672804)) (.spT (.spC (.spT (.lf 13540305 18226052) (.lf 15900542 21331626)) (.spT (.lf 13527121 18182628) (.lf 15885060 21285179))) (.lf 25142352 33729836))) (.spC (.spT (.spC (.spT (.lf 13520522 18122628) (.lf 15877311 21223665)) (.spT (.lf 13500756 18088474) (.lf 15854098 21184978))) (.lf 25130087 33646777)) (.spT (.spC (.spT (.lf 13487581 18053206) (.lf 15838627 21146688)) (.spT (.lf 13474409 18009825) (.lf 15823160 21100286))) (.lf 25117823 33563737)))) (.spC (.spC (.spT (.spC (.spT (.lf 13467837 17966100) (.lf 15815441 21055053)) (.spT (.lf 13461257 17928978) (.lf 15807715 21016423))) (.lf 25093306 33467708)) (.spT (.spC (.spT (.lf 13441532 17892817) (.lf 15784552 20975738)) (.spT (.lf 13441532 17846483) (.lf 15784552 20929403))) (.lf 25081053 33224998))) (.spC (.spT (.spC (.spT (.lf 13422933 17811435) (.lf 15762710 20890089)) (.spT (.lf 13416423 17767062) (.lf 15755066 20844223))) (.lf 25240805 33304874)) (.spT (.spC (.spT (.lf 13403369 17733802) (.lf 15739736 20807969)) (.spT (.lf 13403369 17687958) (.lf 15739736 20762125))) (.lf 25228486 33231975))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13335397 17597273) (.lf 15732081 20731399)) (.spT (.lf 13370837 17557537) (.lf 15701533 20685577))) (.lf 25216216 33149362)) (.spT (.spC (.spT (.lf 13303007 17512883) (.lf 15693870 20639396)) (.spT (.lf 13357811 17483870) (.lf 15686237 20608863))) (.lf 25203909 33066566))) (.spC (.spT (.spC (.spT (.lf 13290066 17446135) (.lf 15678604 20569606)) (.spT (.lf 13277126 17411010) (.lf 15663337 20531440))) (.lf 25203909 32996776)) (.spT (.spC (.spT (.lf 13270643 17376311) (.lf 15655689 20495218)) (.spT (.lf 13257708 17341204) (.lf 15640430 20457071))) (.lf 25191603 32923949)))) (.spC (.spC (.spT (.spC (.spT (.lf 13257712 17302018) (.lf 15640434 20417885)) (.spT (.lf 13251244 17273020) (.lf 15632804 20387367))) (.lf 25191609 32854249)) (.spT (.spC (.spT (.lf 13238310 17239158) (.lf 15617545 20350466)) (.spT (.lf 13231843 17202530) (.lf 15609916 20312318))) (.lf 25191609 32794459))) (.spC (.spT (.spC (.spT (.lf 13218909 17166333) (.lf 15594657 20273081)) (.spT (.lf 13218909 17135815) (.lf 15594657 20242563))) (.lf 25191609 32724704)) (.spT (.spC (.spT (.lf 13154905 17073083) (.lf 15590998 20209554)) (.spT (.lf 13142096 17038185) (.lf 15575817 20171601))) (.lf 25191609 32664913)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B11_sub_72_p0 c4_B11_sub_72_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B11_sub_72_p2 c4_B11_sub_72_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B11_sub_72_p4 c4_B11_sub_72_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B11_sub_72_p6 c4_B11_sub_72_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B11_sub_72_p8 c4_B11_sub_72_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B11_sub_72_p10 c4_B11_sub_72_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) c4_B11_sub_72_p12 c4_B11_sub_72_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) c4_B11_sub_72_p14 c4_B11_sub_72_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14376631 20161230) (.lf 16541202 23230398)) (.spT (.lf 14344324 20128986) (.lf 16541202 23198154))) (.lf 20922244 29361079)) (.spT (.spT (.lf 14309375 20062091) (.lf 16500901 23091554)) (.lf 20912033 29299813))) (.spT (.spC (.spT (.lf 14309348 20036552) (.lf 16500869 23066008)) (.spT (.lf 14281454 19954002) (.lf 16468704 23009719))) (.lf 20871229 29197823))) (.spC (.spT (.spC (.spT (.lf 14228450 19866505) (.lf 16444619 22949871)) (.spT (.lf 14214548 19805249) (.lf 16428552 22885603))) (.lf 20850886 29075710)) (.spT (.spC (.spT (.lf 14161709 19747888) (.lf 16404514 22823734)) (.spT (.lf 14166000 19689758) (.lf 16372443 22759591))) (.lf 20810202 28953656)))) (.spC (.spC (.spT (.spC (.spT (.lf 14120287 19625420) (.lf 16356532 22692270)) (.spT (.lf 14106457 19580364) (.lf 16340512 22644210))) (.lf 20789978 28832255)) (.spT (.spC (.spT (.lf 14078932 19524685) (.lf 16308628 22582553)) (.spT (.lf 14065130 19463728) (.lf 16292639 22518598))) (.lf 20749412 28710557))) (.spC (.spT (.spC (.spT (.lf 14062480 19380699) (.lf 16289569 22466809)) (.spT (.lf 14035174 19323431) (.lf 16257939 22403548))) (.lf 25101752 34743134)) (.spT (.spC (.spT (.lf 14007788 19267521) (.lf 16226216 22341629)) (.spT (.lf 13994162 19223159) (.lf 16210432 22294276))) (.lf 25214404 34609785))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13948879 19163029) (.lf 16194616 22231149)) (.spT (.lf 13903697 19087110) (.lf 16178848 22183843))) (.lf 25189803 34503105)) (.spT (.spC (.spT (.lf 13883363 19036233) (.lf 16155187 22128437)) (.spT (.lf 13876594 18982604) (.lf 16147310 22073300))) (.lf 25165228 34396296))) (.spC (.spT (.spC (.spT (.lf 13856254 18929365) (.lf 16123641 22015531)) (.spT (.lf 13835967 18878801) (.lf 16100034 21960448))) (.lf 25140604 34279256)) (.spT (.spC (.spT (.lf 13822468 18826532) (.lf 16084327 21905173)) (.spT (.lf 13808957 18798097) (.lf 16068604 21873728))) (.lf 25116077 34172656)))) (.spC (.spC (.spT (.spC (.spT (.lf 13795498 18732223) (.lf 16052943 21804857)) (.spT (.lf 13781999 18688108) (.lf 16037235 21757735))) (.lf 25091597 34076091)) (.spT (.spC (.spT (.lf 13768553 18643804) (.lf 16021589 21710437)) (.spT (.lf 13755068 18599732) (.lf 16005897 21663360))) (.lf 25067118 33969698))) (.spC (.spT (.spC (.spT (.lf 13679173 18485040) (.lf 15990266 21608139)) (.spT (.lf 13652351 18451972) (.lf 15958913 21568947))) (.lf 25042638 33863267)) (.spT (.spC (.spT (.lf 13697529 18450476) (.lf 15938943 21501289)) (.spT (.lf 13635267 18349453) (.lf 15938943 21462527))) (.lf 25178555 33917352)))))) = true) ∧
    (evalC4Tree fn4_B11_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13560111 18303151) (.lf 15923800 21413268)) (.spT (.lf 13546920 18259706) (.lf 15908310 21366798))) (.lf 24994414 33672804)) (.spT (.spC (.spT (.lf 13540305 18226052) (.lf 15900542 21331626)) (.spT (.lf 13527121 18182628) (.lf 15885060 21285179))) (.lf 25142352 33729836))) (.spC (.spT (.spC (.spT (.lf 13520522 18122628) (.lf 15877311 21223665)) (.spT (.lf 13500756 18088474) (.lf 15854098 21184978))) (.lf 25130087 33646777)) (.spT (.spC (.spT (.lf 13487581 18053206) (.lf 15838627 21146688)) (.spT (.lf 13474409 18009825) (.lf 15823160 21100286))) (.lf 25117823 33563737)))) (.spC (.spC (.spT (.spC (.spT (.lf 13467837 17966100) (.lf 15815441 21055053)) (.spT (.lf 13461257 17928978) (.lf 15807715 21016423))) (.lf 25093306 33467708)) (.spT (.spC (.spT (.lf 13441532 17892817) (.lf 15784552 20975738)) (.spT (.lf 13441532 17846483) (.lf 15784552 20929403))) (.lf 25081053 33224998))) (.spC (.spT (.spC (.spT (.lf 13422933 17811435) (.lf 15762710 20890089)) (.spT (.lf 13416423 17767062) (.lf 15755066 20844223))) (.lf 25240805 33304874)) (.spT (.spC (.spT (.lf 13403369 17733802) (.lf 15739736 20807969)) (.spT (.lf 13403369 17687958) (.lf 15739736 20762125))) (.lf 25228486 33231975))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13335397 17597273) (.lf 15732081 20731399)) (.spT (.lf 13370837 17557537) (.lf 15701533 20685577))) (.lf 25216216 33149362)) (.spT (.spC (.spT (.lf 13303007 17512883) (.lf 15693870 20639396)) (.spT (.lf 13357811 17483870) (.lf 15686237 20608863))) (.lf 25203909 33066566))) (.spC (.spT (.spC (.spT (.lf 13290066 17446135) (.lf 15678604 20569606)) (.spT (.lf 13277126 17411010) (.lf 15663337 20531440))) (.lf 25203909 32996776)) (.spT (.spC (.spT (.lf 13270643 17376311) (.lf 15655689 20495218)) (.spT (.lf 13257708 17341204) (.lf 15640430 20457071))) (.lf 25191603 32923949)))) (.spC (.spC (.spT (.spC (.spT (.lf 13257712 17302018) (.lf 15640434 20417885)) (.spT (.lf 13251244 17273020) (.lf 15632804 20387367))) (.lf 25191609 32854249)) (.spT (.spC (.spT (.lf 13238310 17239158) (.lf 15617545 20350466)) (.spT (.lf 13231843 17202530) (.lf 15609916 20312318))) (.lf 25191609 32794459))) (.spC (.spT (.spC (.spT (.lf 13218909 17166333) (.lf 15594657 20273081)) (.spT (.lf 13218909 17135815) (.lf 15594657 20242563))) (.lf 25191609 32724704)) (.spT (.spC (.spT (.lf 13154905 17073083) (.lf 15590998 20209554)) (.spT (.lf 13142096 17038185) (.lf 15575817 20171601))) (.lf 25191609 32664913)))))) = true) :=
  ⟨c4_B11_sub_71, c4_B11_sub_72⟩
