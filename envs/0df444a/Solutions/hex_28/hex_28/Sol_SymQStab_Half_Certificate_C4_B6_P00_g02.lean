-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:08:02.368418+00:00
-- url     : https://prove2.me/submissions/5c714187-9016-47e6-9f8f-df666eeb6849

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

private theorem c4_B6_sub_14_p0 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15476673 25876737) (.lf 19048213 31866507)) (.spT (.lf 15319318 25589965) (.lf 18899978 31570037))) (.spC (.spT (.lf 15163240 25287001) (.lf 18752606 31293695)) (.spT (.lf 15045238 25060118) (.lf 18606671 31020068)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_14_p1 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14871271 24829682) (.lf 18480803 30749314)) (.spT (.lf 14762775 24486847) (.lf 18345972 30506619))) (.spC (.spT (.lf 14654868 24271641) (.lf 18211875 30247412)) (.spT (.lf 14554981 24081841) (.lf 18087743 30016882)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_14_p2 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14331015 23751242) (.lf 17984019 29792749)) (.spT (.lf 14233430 23564957) (.lf 17861560 29565324))) (.spC (.spT (.lf 14136225 23379734) (.lf 17739576 29339123)) (.spT (.lf 14053717 23069658) (.lf 17636038 29132046)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_14_p3 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13835068 22899379) (.lf 17533552 28926538)) (.spT (.lf 13754319 22729886) (.lf 17431216 28721866))) (.spC (.spT (.lf 13660582 22431989) (.lf 17312420 28518387)) (.spT (.lf 13580773 22282117) (.lf 17211277 28332957)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_14_p4 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13522881 22124178) (.lf 17137909 28149224)) (.spT (.lf 13430799 21981822) (.lf 17021211 27965842))) (.spC (.spT (.lf 13299118 21778526) (.lf 16938180 27799520)) (.spT (.lf 13155567 21549851) (.lf 16839126 27601412)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_14_p5 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13098295 21421105) (.lf 16765818 27446320)) (.spT (.lf 13028183 21216886) (.lf 16676074 27274991))) (.spC (.spT (.lf 12834922 21019108) (.lf 16594647 27112455)) (.spT (.lf 12772435 20887190) (.lf 16513855 26950871)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_14_p6 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12710234 20771947) (.lf 16433434 26806098)) (.spT (.lf 12660682 20651319) (.lf 16369366 26661945))) (.spC (.spT (.lf 12599066 20425810) (.lf 16289702 26534448)) (.spT (.lf 12537667 20296810) (.lf 16210317 26375679)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_14_p7 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 12425921 20178893) (.lf 12425921 20178893)) (.lf 16147390 26234164)) (.spT (.spC (.lf 12371474 20008982) (.lf 12371474 20008982)) (.lf 16076637 26100520))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_14_p8 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 12254692 19840080) (.lf 12254692 19840080)) (.lf 16006128 25967426)) (.spT (.spC (.lf 12206915 19739164) (.spT (.lf 10327059 16681475) (.lf 12183074 19727243))) (.lf 15943726 25842622))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_14 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 15476673 25876737) (.lf 19048213 31866507)) (.spT (.lf 15319318 25589965) (.lf 18899978 31570037))) (.spC (.spT (.lf 15163240 25287001) (.lf 18752606 31293695)) (.spT (.lf 15045238 25060118) (.lf 18606671 31020068)))) (.spC (.spC (.spT (.lf 14871271 24829682) (.lf 18480803 30749314)) (.spT (.lf 14762775 24486847) (.lf 18345972 30506619))) (.spC (.spT (.lf 14654868 24271641) (.lf 18211875 30247412)) (.spT (.lf 14554981 24081841) (.lf 18087743 30016882))))) (.spC (.spC (.spC (.spT (.lf 14331015 23751242) (.lf 17984019 29792749)) (.spT (.lf 14233430 23564957) (.lf 17861560 29565324))) (.spC (.spT (.lf 14136225 23379734) (.lf 17739576 29339123)) (.spT (.lf 14053717 23069658) (.lf 17636038 29132046)))) (.spC (.spC (.spT (.lf 13835068 22899379) (.lf 17533552 28926538)) (.spT (.lf 13754319 22729886) (.lf 17431216 28721866))) (.spC (.spT (.lf 13660582 22431989) (.lf 17312420 28518387)) (.spT (.lf 13580773 22282117) (.lf 17211277 28332957)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13522881 22124178) (.lf 17137909 28149224)) (.spT (.lf 13430799 21981822) (.lf 17021211 27965842))) (.spC (.spT (.lf 13299118 21778526) (.lf 16938180 27799520)) (.spT (.lf 13155567 21549851) (.lf 16839126 27601412)))) (.spC (.spC (.spT (.lf 13098295 21421105) (.lf 16765818 27446320)) (.spT (.lf 13028183 21216886) (.lf 16676074 27274991))) (.spC (.spT (.lf 12834922 21019108) (.lf 16594647 27112455)) (.spT (.lf 12772435 20887190) (.lf 16513855 26950871))))) (.spC (.spC (.spC (.spT (.lf 12710234 20771947) (.lf 16433434 26806098)) (.spT (.lf 12660682 20651319) (.lf 16369366 26661945))) (.spC (.spT (.lf 12599066 20425810) (.lf 16289702 26534448)) (.spT (.lf 12537667 20296810) (.lf 16210317 26375679)))) (.spC (.spC (.spT (.spC (.lf 12425921 20178893) (.lf 12425921 20178893)) (.lf 16147390 26234164)) (.spT (.spC (.lf 12371474 20008982) (.lf 12371474 20008982)) (.lf 16076637 26100520))) (.spC (.spT (.spC (.lf 12254692 19840080) (.lf 12254692 19840080)) (.lf 16006128 25967426)) (.spT (.spC (.lf 12206915 19739164) (.spT (.lf 10327059 16681475) (.lf 12183074 19727243))) (.lf 15943726 25842622))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B6_sub_14_p0 c4_B6_sub_14_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B6_sub_14_p2 c4_B6_sub_14_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B6_sub_14_p4 c4_B6_sub_14_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B6_sub_14_p6 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩) (by decide +kernel) c4_B6_sub_14_p7 c4_B6_sub_14_p8))))

private theorem c4_B6_sub_15_p0 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10290964 16627388) (.lf 12140492 19662511)) (.spT (.lf 10242161 16569534) (.lf 12110823 19597240))) (.lf 15872470 25714956)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p1 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10191238 16468940) (.lf 12078505 19535747)) (.spT (.lf 10161469 16413213) (.lf 12043222 19471062))) (.lf 15810589 25591194)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p2 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10133856 16359596) (.lf 12010496 19409136)) (.spT (.lf 10099438 16300024) (.lf 11969704 19339206))) (.lf 15748934 25467823)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p3 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10074769 16255708) (.lf 11940467 19287467)) (.spT (.lf 10045368 16200672) (.lf 11905621 19223584))) (.lf 15695183 25360322)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p4 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9979311 16102261) (.lf 11882342 19165677)) (.spT (.lf 9950160 16053360) (.lf 11847632 19107827))) (.lf 15633989 25237994)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p5 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9921047 16000725) (.lf 11812968 19046255)) (.spT (.lf 9892010 15946252) (.lf 11778393 18982869))) (.lf 15573038 25123711)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p6 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9867953 15903963) (.lf 11749749 18933196)) (.spT (.lf 9853491 15810913) (.lf 11732529 18881536))) (.lf 15512398 25009946)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p7 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9769387 15757787) (.lf 11686744 18816427)) (.spT (.lf 9740682 15720989) (.lf 11652405 18770642))) (.lf 15466996 24904008)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p8 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9718771 15661602) (.lf 11626194 18704395)) (.spT (.lf 9699808 15571171) (.lf 11603508 18653353))) (.lf 15406227 24797443)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p9 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9671446 15521311) (.lf 11569580 18594481)) (.spT (.lf 9652538 15482082) (.lf 11546961 18549243))) (.lf 15361180 24692332)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p10 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9630666 15438180) (.lf 11520797 18498391)) (.spT (.lf 9602561 15391075) (.lf 11487176 18442356))) (.lf 15301292 24587529)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p11 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9579127 15345534) (.lf 11459142 18389368)) (.spT (.lf 9555774 15302670) (.lf 11431207 18339084))) (.lf 15256508 24483032)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p12 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9532584 15254416) (.lf 11403465 18283462)) (.spT (.lf 9509322 15217285) (.lf 11375638 18238939))) (.lf 15197199 24386829)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p13 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9443148 15127191) (.lf 11349511 18186239)) (.spT (.lf 9420183 15084949) (.lf 11321910 18136557))) (.lf 15152720 24297870)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p14 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9353117 14997834) (.lf 11294330 18086127)) (.spT (.lf 9334885 14954317) (.lf 11272314 18036591))) (.lf 15108442 24201916)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_15_p15 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9313110 14918621) (.lf 11246020 17993704)) (.spT (.lf 9285985 14872985) (.lf 11213265 17939112))) (.lf 15064265 24113562)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_15 :
    evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10290964 16627388) (.lf 12140492 19662511)) (.spT (.lf 10242161 16569534) (.lf 12110823 19597240))) (.lf 15872470 25714956)) (.spT (.spC (.spT (.lf 10191238 16468940) (.lf 12078505 19535747)) (.spT (.lf 10161469 16413213) (.lf 12043222 19471062))) (.lf 15810589 25591194))) (.spC (.spT (.spC (.spT (.lf 10133856 16359596) (.lf 12010496 19409136)) (.spT (.lf 10099438 16300024) (.lf 11969704 19339206))) (.lf 15748934 25467823)) (.spT (.spC (.spT (.lf 10074769 16255708) (.lf 11940467 19287467)) (.spT (.lf 10045368 16200672) (.lf 11905621 19223584))) (.lf 15695183 25360322)))) (.spC (.spC (.spT (.spC (.spT (.lf 9979311 16102261) (.lf 11882342 19165677)) (.spT (.lf 9950160 16053360) (.lf 11847632 19107827))) (.lf 15633989 25237994)) (.spT (.spC (.spT (.lf 9921047 16000725) (.lf 11812968 19046255)) (.spT (.lf 9892010 15946252) (.lf 11778393 18982869))) (.lf 15573038 25123711))) (.spC (.spT (.spC (.spT (.lf 9867953 15903963) (.lf 11749749 18933196)) (.spT (.lf 9853491 15810913) (.lf 11732529 18881536))) (.lf 15512398 25009946)) (.spT (.spC (.spT (.lf 9769387 15757787) (.lf 11686744 18816427)) (.spT (.lf 9740682 15720989) (.lf 11652405 18770642))) (.lf 15466996 24904008))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9718771 15661602) (.lf 11626194 18704395)) (.spT (.lf 9699808 15571171) (.lf 11603508 18653353))) (.lf 15406227 24797443)) (.spT (.spC (.spT (.lf 9671446 15521311) (.lf 11569580 18594481)) (.spT (.lf 9652538 15482082) (.lf 11546961 18549243))) (.lf 15361180 24692332))) (.spC (.spT (.spC (.spT (.lf 9630666 15438180) (.lf 11520797 18498391)) (.spT (.lf 9602561 15391075) (.lf 11487176 18442356))) (.lf 15301292 24587529)) (.spT (.spC (.spT (.lf 9579127 15345534) (.lf 11459142 18389368)) (.spT (.lf 9555774 15302670) (.lf 11431207 18339084))) (.lf 15256508 24483032)))) (.spC (.spC (.spT (.spC (.spT (.lf 9532584 15254416) (.lf 11403465 18283462)) (.spT (.lf 9509322 15217285) (.lf 11375638 18238939))) (.lf 15197199 24386829)) (.spT (.spC (.spT (.lf 9443148 15127191) (.lf 11349511 18186239)) (.spT (.lf 9420183 15084949) (.lf 11321910 18136557))) (.lf 15152720 24297870))) (.spC (.spT (.spC (.spT (.lf 9353117 14997834) (.lf 11294330 18086127)) (.spT (.lf 9334885 14954317) (.lf 11272314 18036591))) (.lf 15108442 24201916)) (.spT (.spC (.spT (.lf 9313110 14918621) (.lf 11246020 17993704)) (.spT (.lf 9285985 14872985) (.lf 11213265 17939112))) (.lf 15064265 24113562)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩) (by decide +kernel) c4_B6_sub_15_p0 c4_B6_sub_15_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩) (by decide +kernel) c4_B6_sub_15_p2 c4_B6_sub_15_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩) (by decide +kernel) c4_B6_sub_15_p4 c4_B6_sub_15_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩) (by decide +kernel) c4_B6_sub_15_p6 c4_B6_sub_15_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩) (by decide +kernel) c4_B6_sub_15_p8 c4_B6_sub_15_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩) (by decide +kernel) c4_B6_sub_15_p10 c4_B6_sub_15_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩) (by decide +kernel) c4_B6_sub_15_p12 c4_B6_sub_15_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩) (by decide +kernel) c4_B6_sub_15_p14 c4_B6_sub_15_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 15476673 25876737) (.lf 19048213 31866507)) (.spT (.lf 15319318 25589965) (.lf 18899978 31570037))) (.spC (.spT (.lf 15163240 25287001) (.lf 18752606 31293695)) (.spT (.lf 15045238 25060118) (.lf 18606671 31020068)))) (.spC (.spC (.spT (.lf 14871271 24829682) (.lf 18480803 30749314)) (.spT (.lf 14762775 24486847) (.lf 18345972 30506619))) (.spC (.spT (.lf 14654868 24271641) (.lf 18211875 30247412)) (.spT (.lf 14554981 24081841) (.lf 18087743 30016882))))) (.spC (.spC (.spC (.spT (.lf 14331015 23751242) (.lf 17984019 29792749)) (.spT (.lf 14233430 23564957) (.lf 17861560 29565324))) (.spC (.spT (.lf 14136225 23379734) (.lf 17739576 29339123)) (.spT (.lf 14053717 23069658) (.lf 17636038 29132046)))) (.spC (.spC (.spT (.lf 13835068 22899379) (.lf 17533552 28926538)) (.spT (.lf 13754319 22729886) (.lf 17431216 28721866))) (.spC (.spT (.lf 13660582 22431989) (.lf 17312420 28518387)) (.spT (.lf 13580773 22282117) (.lf 17211277 28332957)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13522881 22124178) (.lf 17137909 28149224)) (.spT (.lf 13430799 21981822) (.lf 17021211 27965842))) (.spC (.spT (.lf 13299118 21778526) (.lf 16938180 27799520)) (.spT (.lf 13155567 21549851) (.lf 16839126 27601412)))) (.spC (.spC (.spT (.lf 13098295 21421105) (.lf 16765818 27446320)) (.spT (.lf 13028183 21216886) (.lf 16676074 27274991))) (.spC (.spT (.lf 12834922 21019108) (.lf 16594647 27112455)) (.spT (.lf 12772435 20887190) (.lf 16513855 26950871))))) (.spC (.spC (.spC (.spT (.lf 12710234 20771947) (.lf 16433434 26806098)) (.spT (.lf 12660682 20651319) (.lf 16369366 26661945))) (.spC (.spT (.lf 12599066 20425810) (.lf 16289702 26534448)) (.spT (.lf 12537667 20296810) (.lf 16210317 26375679)))) (.spC (.spC (.spT (.spC (.lf 12425921 20178893) (.lf 12425921 20178893)) (.lf 16147390 26234164)) (.spT (.spC (.lf 12371474 20008982) (.lf 12371474 20008982)) (.lf 16076637 26100520))) (.spC (.spT (.spC (.lf 12254692 19840080) (.lf 12254692 19840080)) (.lf 16006128 25967426)) (.spT (.spC (.lf 12206915 19739164) (.spT (.lf 10327059 16681475) (.lf 12183074 19727243))) (.lf 15943726 25842622))))))) = true) ∧
    (evalC4Tree fn4_B6_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10290964 16627388) (.lf 12140492 19662511)) (.spT (.lf 10242161 16569534) (.lf 12110823 19597240))) (.lf 15872470 25714956)) (.spT (.spC (.spT (.lf 10191238 16468940) (.lf 12078505 19535747)) (.spT (.lf 10161469 16413213) (.lf 12043222 19471062))) (.lf 15810589 25591194))) (.spC (.spT (.spC (.spT (.lf 10133856 16359596) (.lf 12010496 19409136)) (.spT (.lf 10099438 16300024) (.lf 11969704 19339206))) (.lf 15748934 25467823)) (.spT (.spC (.spT (.lf 10074769 16255708) (.lf 11940467 19287467)) (.spT (.lf 10045368 16200672) (.lf 11905621 19223584))) (.lf 15695183 25360322)))) (.spC (.spC (.spT (.spC (.spT (.lf 9979311 16102261) (.lf 11882342 19165677)) (.spT (.lf 9950160 16053360) (.lf 11847632 19107827))) (.lf 15633989 25237994)) (.spT (.spC (.spT (.lf 9921047 16000725) (.lf 11812968 19046255)) (.spT (.lf 9892010 15946252) (.lf 11778393 18982869))) (.lf 15573038 25123711))) (.spC (.spT (.spC (.spT (.lf 9867953 15903963) (.lf 11749749 18933196)) (.spT (.lf 9853491 15810913) (.lf 11732529 18881536))) (.lf 15512398 25009946)) (.spT (.spC (.spT (.lf 9769387 15757787) (.lf 11686744 18816427)) (.spT (.lf 9740682 15720989) (.lf 11652405 18770642))) (.lf 15466996 24904008))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9718771 15661602) (.lf 11626194 18704395)) (.spT (.lf 9699808 15571171) (.lf 11603508 18653353))) (.lf 15406227 24797443)) (.spT (.spC (.spT (.lf 9671446 15521311) (.lf 11569580 18594481)) (.spT (.lf 9652538 15482082) (.lf 11546961 18549243))) (.lf 15361180 24692332))) (.spC (.spT (.spC (.spT (.lf 9630666 15438180) (.lf 11520797 18498391)) (.spT (.lf 9602561 15391075) (.lf 11487176 18442356))) (.lf 15301292 24587529)) (.spT (.spC (.spT (.lf 9579127 15345534) (.lf 11459142 18389368)) (.spT (.lf 9555774 15302670) (.lf 11431207 18339084))) (.lf 15256508 24483032)))) (.spC (.spC (.spT (.spC (.spT (.lf 9532584 15254416) (.lf 11403465 18283462)) (.spT (.lf 9509322 15217285) (.lf 11375638 18238939))) (.lf 15197199 24386829)) (.spT (.spC (.spT (.lf 9443148 15127191) (.lf 11349511 18186239)) (.spT (.lf 9420183 15084949) (.lf 11321910 18136557))) (.lf 15152720 24297870))) (.spC (.spT (.spC (.spT (.lf 9353117 14997834) (.lf 11294330 18086127)) (.spT (.lf 9334885 14954317) (.lf 11272314 18036591))) (.lf 15108442 24201916)) (.spT (.spC (.spT (.lf 9313110 14918621) (.lf 11246020 17993704)) (.spT (.lf 9285985 14872985) (.lf 11213265 17939112))) (.lf 15064265 24113562)))))) = true) :=
  ⟨c4_B6_sub_14, c4_B6_sub_15⟩
