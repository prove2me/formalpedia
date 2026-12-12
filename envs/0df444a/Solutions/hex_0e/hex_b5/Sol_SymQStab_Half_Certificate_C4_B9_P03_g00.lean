-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:38:58.135762+00:00
-- url     : https://prove2.me/submissions/74ca36bb-58cb-469a-b3b2-64da7139dda1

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

private theorem c4_B9_sub_82_p0 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15191216 18538881) (.lf 17839226 21744367)) (.spT (.lf 15176352 18489754) (.lf 17821771 21726911))) (.lf 28345853 34673918)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p1 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15183759 18492201) (.lf 17830469 21696114)) (.spT (.lf 15168887 18460412) (.lf 17813005 21661186))) (.lf 28359687 34631975)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p2 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15168902 18404069) (.lf 17813022 21639637)) (.spT (.lf 15134111 18369141) (.lf 17813022 21604710))) (.lf 28359714 34575511)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p3 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15162893 18359486) (.lf 17805966 21593773)) (.spT (.lf 15128116 18324911) (.lf 17805966 21559198))) (.lf 28540349 34530352)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p4 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15086047 18260587) (.lf 17797365 21528072)) (.spT (.lf 15086047 18243291) (.lf 17797365 21510776))) (.lf 28554285 34488264)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p5 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15071429 18206252) (.lf 17780119 21470571)) (.spT (.lf 15071429 18188939) (.lf 17780119 21453258))) (.lf 28582170 34460732)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p6 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15071444 18160996) (.lf 17780136 21425317)) (.spT (.lf 15071444 18143683) (.lf 17780136 21408005))) (.lf 28582197 34415491)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p7 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15064120 18114194) (.lf 17771497 21376930)) (.spT (.lf 15056779 18089802) (.lf 17762836 21350948))) (.lf 28596153 34373446)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p8 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15056761 18061435) (.lf 17762815 21322577)) (.spT (.lf 15049417 18037032) (.lf 17754150 21296583))) (.lf 28610069 34342747)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p9 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15049420 18014558) (.lf 17754155 21274110)) (.spT (.lf 15049420 17997220) (.lf 17754155 21256772))) (.lf 28624045 34300640)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p10 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15042057 17970360) (.lf 17745469 21228317)) (.spT (.lf 15042057 17944340) (.lf 17745469 21202297))) (.lf 28638008 34269876)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p11 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15042036 17921315) (.lf 17745443 21179267)) (.spT (.lf 15007377 17903951) (.lf 17745443 21161904))) (.lf 28665989 34242249)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p12 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15034637 17885756) (.lf 17736715 21142106)) (.spT (.lf 14999995 17851012) (.lf 17736715 21107362))) (.lf 28679952 34211451)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p13 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14996558 17831985) (.lf 17732651 21087589)) (.spT (.lf 14996558 17780059) (.lf 17732651 21070297))) (.lf 28784759 34180607)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p14 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14961928 17794728) (.lf 17732655 21050333)) (.spT (.lf 14961928 17742794) (.lf 17732655 21033033))) (.lf 28798807 34149741)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_82_p15 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14961942 17745554) (.lf 17732672 21001162)) (.spT (.lf 14961942 17728237) (.lf 17732672 20983845))) (.lf 28826959 34122034)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_82 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15191216 18538881) (.lf 17839226 21744367)) (.spT (.lf 15176352 18489754) (.lf 17821771 21726911))) (.lf 28345853 34673918)) (.spT (.spC (.spT (.lf 15183759 18492201) (.lf 17830469 21696114)) (.spT (.lf 15168887 18460412) (.lf 17813005 21661186))) (.lf 28359687 34631975))) (.spC (.spT (.spC (.spT (.lf 15168902 18404069) (.lf 17813022 21639637)) (.spT (.lf 15134111 18369141) (.lf 17813022 21604710))) (.lf 28359714 34575511)) (.spT (.spC (.spT (.lf 15162893 18359486) (.lf 17805966 21593773)) (.spT (.lf 15128116 18324911) (.lf 17805966 21559198))) (.lf 28540349 34530352)))) (.spC (.spC (.spT (.spC (.spT (.lf 15086047 18260587) (.lf 17797365 21528072)) (.spT (.lf 15086047 18243291) (.lf 17797365 21510776))) (.lf 28554285 34488264)) (.spT (.spC (.spT (.lf 15071429 18206252) (.lf 17780119 21470571)) (.spT (.lf 15071429 18188939) (.lf 17780119 21453258))) (.lf 28582170 34460732))) (.spC (.spT (.spC (.spT (.lf 15071444 18160996) (.lf 17780136 21425317)) (.spT (.lf 15071444 18143683) (.lf 17780136 21408005))) (.lf 28582197 34415491)) (.spT (.spC (.spT (.lf 15064120 18114194) (.lf 17771497 21376930)) (.spT (.lf 15056779 18089802) (.lf 17762836 21350948))) (.lf 28596153 34373446))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15056761 18061435) (.lf 17762815 21322577)) (.spT (.lf 15049417 18037032) (.lf 17754150 21296583))) (.lf 28610069 34342747)) (.spT (.spC (.spT (.lf 15049420 18014558) (.lf 17754155 21274110)) (.spT (.lf 15049420 17997220) (.lf 17754155 21256772))) (.lf 28624045 34300640))) (.spC (.spT (.spC (.spT (.lf 15042057 17970360) (.lf 17745469 21228317)) (.spT (.lf 15042057 17944340) (.lf 17745469 21202297))) (.lf 28638008 34269876)) (.spT (.spC (.spT (.lf 15042036 17921315) (.lf 17745443 21179267)) (.spT (.lf 15007377 17903951) (.lf 17745443 21161904))) (.lf 28665989 34242249)))) (.spC (.spC (.spT (.spC (.spT (.lf 15034637 17885756) (.lf 17736715 21142106)) (.spT (.lf 14999995 17851012) (.lf 17736715 21107362))) (.lf 28679952 34211451)) (.spT (.spC (.spT (.lf 14996558 17831985) (.lf 17732651 21087589)) (.spT (.lf 14996558 17780059) (.lf 17732651 21070297))) (.lf 28784759 34180607))) (.spC (.spT (.spC (.spT (.lf 14961928 17794728) (.lf 17732655 21050333)) (.spT (.lf 14961928 17742794) (.lf 17732655 21033033))) (.lf 28798807 34149741)) (.spT (.spC (.spT (.lf 14961942 17745554) (.lf 17732672 21001162)) (.spT (.lf 14961942 17728237) (.lf 17732672 20983845))) (.lf 28826959 34122034)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) c4_B9_sub_82_p0 c4_B9_sub_82_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) c4_B9_sub_82_p2 c4_B9_sub_82_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) c4_B9_sub_82_p4 c4_B9_sub_82_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) c4_B9_sub_82_p6 c4_B9_sub_82_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) c4_B9_sub_82_p8 c4_B9_sub_82_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) c4_B9_sub_82_p10 c4_B9_sub_82_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) c4_B9_sub_82_p12 c4_B9_sub_82_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) c4_B9_sub_82_p14 c4_B9_sub_82_p15))))

private theorem c4_B9_sub_83_p0 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38067293 48033212) (.lf 43120474 54349688)) (.spT (.lf 38104486 47984911) (.lf 43162604 54307558))) (.spC (.spT (.lf 38160367 48017861) (.lf 43225903 54265355)) (.spT (.lf 38216294 47903039) (.lf 43289253 54244238)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_83_p1 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38272056 47936308) (.lf 43352418 54202087)) (.spT (.lf 38328146 47884768) (.lf 43415953 54159730))) (.spC (.spT (.lf 38384401 47854318) (.lf 43479675 54138490)) (.spT (.lf 38440655 47802627) (.lf 43543397 54096008)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_83_p2 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38496458 47772040) (.lf 43606607 54074558)) (.spT (.lf 38552877 47741501) (.lf 43670515 54053255))) (.spC (.spT (.lf 38609461 47689548) (.lf 43734611 54010566)) (.spT (.lf 38684907 47655831) (.lf 43820072 53989201)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_83_p3 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38741797 47624911) (.lf 43884513 53967595)) (.spT (.lf 38626928 47594162) (.lf 43948860 53946146))) (.spC (.spT (.lf 38874456 47581744) (.lf 44034782 53946146)) (.spT (.lf 38931429 47550905) (.lf 44099317 53924634)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_83_p4 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39006932 47516048) (.lf 44184843 53902139)) (.spT (.lf 39064099 47485104) (.lf 44249599 53880554))) (.spC (.spT (.lf 38967283 47472558) (.lf 44336108 53880511)) (.spT (.lf 39043465 47460030) (.lf 44422787 53880511)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_83_p5 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39100631 47429055) (.lf 44487829 53858937)) (.spT (.lf 39177074 47416485) (.lf 44574804 53858937))) (.spC (.spT (.lf 39253667 47403847) (.lf 44661950 53858894)) (.spT (.lf 39330409 47391227) (.lf 44749265 53858894)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_83_p6 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39407312 47378325) (.lf 44836764 53858639)) (.spT (.lf 39484355 47365656) (.lf 44924421 53858639))) (.spC (.spT (.lf 39561548 47352962) (.lf 45012250 53858639)) (.spT (.lf 39638892 47340243) (.lf 45100251 53858639)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_83_p7 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39716389 47327499) (.lf 45188425 53858639)) (.spT (.lf 39794036 47314731) (.lf 45276770 53858639))) (.spC (.spT (.lf 39871835 47301894) (.lf 45365287 53858596)) (.spT (.lf 39949785 47311248) (.lf 45453978 53880768)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_83 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38067293 48033212) (.lf 43120474 54349688)) (.spT (.lf 38104486 47984911) (.lf 43162604 54307558))) (.spC (.spT (.lf 38160367 48017861) (.lf 43225903 54265355)) (.spT (.lf 38216294 47903039) (.lf 43289253 54244238)))) (.spC (.spC (.spT (.lf 38272056 47936308) (.lf 43352418 54202087)) (.spT (.lf 38328146 47884768) (.lf 43415953 54159730))) (.spC (.spT (.lf 38384401 47854318) (.lf 43479675 54138490)) (.spT (.lf 38440655 47802627) (.lf 43543397 54096008))))) (.spC (.spC (.spC (.spT (.lf 38496458 47772040) (.lf 43606607 54074558)) (.spT (.lf 38552877 47741501) (.lf 43670515 54053255))) (.spC (.spT (.lf 38609461 47689548) (.lf 43734611 54010566)) (.spT (.lf 38684907 47655831) (.lf 43820072 53989201)))) (.spC (.spC (.spT (.lf 38741797 47624911) (.lf 43884513 53967595)) (.spT (.lf 38626928 47594162) (.lf 43948860 53946146))) (.spC (.spT (.lf 38874456 47581744) (.lf 44034782 53946146)) (.spT (.lf 38931429 47550905) (.lf 44099317 53924634)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39006932 47516048) (.lf 44184843 53902139)) (.spT (.lf 39064099 47485104) (.lf 44249599 53880554))) (.spC (.spT (.lf 38967283 47472558) (.lf 44336108 53880511)) (.spT (.lf 39043465 47460030) (.lf 44422787 53880511)))) (.spC (.spC (.spT (.lf 39100631 47429055) (.lf 44487829 53858937)) (.spT (.lf 39177074 47416485) (.lf 44574804 53858937))) (.spC (.spT (.lf 39253667 47403847) (.lf 44661950 53858894)) (.spT (.lf 39330409 47391227) (.lf 44749265 53858894))))) (.spC (.spC (.spC (.spT (.lf 39407312 47378325) (.lf 44836764 53858639)) (.spT (.lf 39484355 47365656) (.lf 44924421 53858639))) (.spC (.spT (.lf 39561548 47352962) (.lf 45012250 53858639)) (.spT (.lf 39638892 47340243) (.lf 45100251 53858639)))) (.spC (.spC (.spT (.lf 39716389 47327499) (.lf 45188425 53858639)) (.spT (.lf 39794036 47314731) (.lf 45276770 53858639))) (.spC (.spT (.lf 39871835 47301894) (.lf 45365287 53858596)) (.spT (.lf 39949785 47311248) (.lf 45453978 53880768))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B9_sub_83_p0 c4_B9_sub_83_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B9_sub_83_p2 c4_B9_sub_83_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B9_sub_83_p4 c4_B9_sub_83_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B9_sub_83_p6 c4_B9_sub_83_p7)))

private theorem c4_B9_sub_84_p0 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63377817 79613244) (.lf 73084330 92174613)) (.spT (.lf 63657014 79557908) (.lf 73406287 92174613))) (.spC (.spT (.lf 63617874 79508261) (.lf 73693103 92174263)) (.spT (.lf 63929421 79482322) (.lf 74053989 92210351)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_84_p1 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64242951 79456416) (.lf 74417174 92246868)) (.spT (.lf 64525821 79472914) (.lf 74744842 92319683))) (.spC (.spT (.lf 64810356 79745967) (.lf 75074440 92356127)) (.spT (.lf 65127433 79721002) (.lf 75441732 92392856)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_84_p2 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65295304 79619116) (.lf 75807700 92500503)) (.spT (.lf 65465967 79667360) (.lf 76178580 92611767))) (.spC (.spT (.lf 65786067 79828048) (.lf 76551060 92686234)) (.spT (.lf 66108232 79840056) (.lf 76925943 92761210)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_84_p3 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66430310 79927360) (.lf 77300724 92911466)) (.spT (.lf 66755630 79939486) (.lf 77679278 92987177))) (.spC (.spT (.lf 67148123 80015159) (.lf 78135997 93139565)) (.spT (.lf 67476958 80103945) (.lf 78518642 93292623)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_84 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 63377817 79613244) (.lf 73084330 92174613)) (.spT (.lf 63657014 79557908) (.lf 73406287 92174613))) (.spC (.spT (.lf 63617874 79508261) (.lf 73693103 92174263)) (.spT (.lf 63929421 79482322) (.lf 74053989 92210351)))) (.spC (.spC (.spT (.lf 64242951 79456416) (.lf 74417174 92246868)) (.spT (.lf 64525821 79472914) (.lf 74744842 92319683))) (.spC (.spT (.lf 64810356 79745967) (.lf 75074440 92356127)) (.spT (.lf 65127433 79721002) (.lf 75441732 92392856))))) (.spC (.spC (.spC (.spT (.lf 65295304 79619116) (.lf 75807700 92500503)) (.spT (.lf 65465967 79667360) (.lf 76178580 92611767))) (.spC (.spT (.lf 65786067 79828048) (.lf 76551060 92686234)) (.spT (.lf 66108232 79840056) (.lf 76925943 92761210)))) (.spC (.spC (.spT (.lf 66430310 79927360) (.lf 77300724 92911466)) (.spT (.lf 66755630 79939486) (.lf 77679278 92987177))) (.spC (.spT (.lf 67148123 80015159) (.lf 78135997 93139565)) (.spT (.lf 67476958 80103945) (.lf 78518642 93292623)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B9_sub_84_p0 c4_B9_sub_84_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B9_sub_84_p2 c4_B9_sub_84_p3))

private theorem c4_B9_sub_85_p0 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 113299604 142634232) (.lf 133049077 167840796)) (.spT (.lf 114261194 143016622) (.lf 134486738 168232885))) (.spC (.spT (.lf 115496456 143139198) (.lf 135940657 168628071)) (.spT (.lf 116474854 143397672) (.lf 137408122 169161695)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_85_p1 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 117840957 144165550) (.lf 139019747 169688707)) (.spT (.lf 119230045 144410934) (.lf 140658486 170234953))) (.spC (.spT (.lf 120635604 144935590) (.lf 142316658 171064039)) (.spT (.lf 122057635 145749271) (.lf 143994261 171623240)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_85 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 113299604 142634232) (.lf 133049077 167840796)) (.spT (.lf 114261194 143016622) (.lf 134486738 168232885))) (.spC (.spT (.lf 115496456 143139198) (.lf 135940657 168628071)) (.spT (.lf 116474854 143397672) (.lf 137408122 169161695)))) (.spC (.spC (.spT (.lf 117840957 144165550) (.lf 139019747 169688707)) (.spT (.lf 119230045 144410934) (.lf 140658486 170234953))) (.spC (.spT (.lf 120635604 144935590) (.lf 142316658 171064039)) (.spT (.lf 122057635 145749271) (.lf 143994261 171623240))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B9_sub_85_p0 c4_B9_sub_85_p1)

theorem c4_B9_sub_86 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 213552223 268942869) (.lf 253098931 319364922)) (.spT (.lf 218616703 271260181) (.lf 259101278 321865900))) (.spC (.spT (.lf 224212953 273557775) (.lf 265733870 324420898)) (.spT (.lf 229984772 275405661) (.lf 272574544 327578133)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_87 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 414179922 522235717) (.lf 414179922 522235717)) (.lf 568896784 721157397)) (.spT (.spC (.lf 437603430 531726061) (.lf 437603430 531726061)) (.lf 599678774 734320241))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_88 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 720640157 918531131) (.lf 795189139 1016376670)) (.lf 814273678 1024328561)) (.lf 1108316951 1406961794)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_89 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1387059640 1775767081) (.lf 1648993649 2132949821)) (.spT (.lf 2008882318 2625320816) (.lf 2122666668 2782264747))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15191216 18538881) (.lf 17839226 21744367)) (.spT (.lf 15176352 18489754) (.lf 17821771 21726911))) (.lf 28345853 34673918)) (.spT (.spC (.spT (.lf 15183759 18492201) (.lf 17830469 21696114)) (.spT (.lf 15168887 18460412) (.lf 17813005 21661186))) (.lf 28359687 34631975))) (.spC (.spT (.spC (.spT (.lf 15168902 18404069) (.lf 17813022 21639637)) (.spT (.lf 15134111 18369141) (.lf 17813022 21604710))) (.lf 28359714 34575511)) (.spT (.spC (.spT (.lf 15162893 18359486) (.lf 17805966 21593773)) (.spT (.lf 15128116 18324911) (.lf 17805966 21559198))) (.lf 28540349 34530352)))) (.spC (.spC (.spT (.spC (.spT (.lf 15086047 18260587) (.lf 17797365 21528072)) (.spT (.lf 15086047 18243291) (.lf 17797365 21510776))) (.lf 28554285 34488264)) (.spT (.spC (.spT (.lf 15071429 18206252) (.lf 17780119 21470571)) (.spT (.lf 15071429 18188939) (.lf 17780119 21453258))) (.lf 28582170 34460732))) (.spC (.spT (.spC (.spT (.lf 15071444 18160996) (.lf 17780136 21425317)) (.spT (.lf 15071444 18143683) (.lf 17780136 21408005))) (.lf 28582197 34415491)) (.spT (.spC (.spT (.lf 15064120 18114194) (.lf 17771497 21376930)) (.spT (.lf 15056779 18089802) (.lf 17762836 21350948))) (.lf 28596153 34373446))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15056761 18061435) (.lf 17762815 21322577)) (.spT (.lf 15049417 18037032) (.lf 17754150 21296583))) (.lf 28610069 34342747)) (.spT (.spC (.spT (.lf 15049420 18014558) (.lf 17754155 21274110)) (.spT (.lf 15049420 17997220) (.lf 17754155 21256772))) (.lf 28624045 34300640))) (.spC (.spT (.spC (.spT (.lf 15042057 17970360) (.lf 17745469 21228317)) (.spT (.lf 15042057 17944340) (.lf 17745469 21202297))) (.lf 28638008 34269876)) (.spT (.spC (.spT (.lf 15042036 17921315) (.lf 17745443 21179267)) (.spT (.lf 15007377 17903951) (.lf 17745443 21161904))) (.lf 28665989 34242249)))) (.spC (.spC (.spT (.spC (.spT (.lf 15034637 17885756) (.lf 17736715 21142106)) (.spT (.lf 14999995 17851012) (.lf 17736715 21107362))) (.lf 28679952 34211451)) (.spT (.spC (.spT (.lf 14996558 17831985) (.lf 17732651 21087589)) (.spT (.lf 14996558 17780059) (.lf 17732651 21070297))) (.lf 28784759 34180607))) (.spC (.spT (.spC (.spT (.lf 14961928 17794728) (.lf 17732655 21050333)) (.spT (.lf 14961928 17742794) (.lf 17732655 21033033))) (.lf 28798807 34149741)) (.spT (.spC (.spT (.lf 14961942 17745554) (.lf 17732672 21001162)) (.spT (.lf 14961942 17728237) (.lf 17732672 20983845))) (.lf 28826959 34122034)))))) = true) ∧
    (evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38067293 48033212) (.lf 43120474 54349688)) (.spT (.lf 38104486 47984911) (.lf 43162604 54307558))) (.spC (.spT (.lf 38160367 48017861) (.lf 43225903 54265355)) (.spT (.lf 38216294 47903039) (.lf 43289253 54244238)))) (.spC (.spC (.spT (.lf 38272056 47936308) (.lf 43352418 54202087)) (.spT (.lf 38328146 47884768) (.lf 43415953 54159730))) (.spC (.spT (.lf 38384401 47854318) (.lf 43479675 54138490)) (.spT (.lf 38440655 47802627) (.lf 43543397 54096008))))) (.spC (.spC (.spC (.spT (.lf 38496458 47772040) (.lf 43606607 54074558)) (.spT (.lf 38552877 47741501) (.lf 43670515 54053255))) (.spC (.spT (.lf 38609461 47689548) (.lf 43734611 54010566)) (.spT (.lf 38684907 47655831) (.lf 43820072 53989201)))) (.spC (.spC (.spT (.lf 38741797 47624911) (.lf 43884513 53967595)) (.spT (.lf 38626928 47594162) (.lf 43948860 53946146))) (.spC (.spT (.lf 38874456 47581744) (.lf 44034782 53946146)) (.spT (.lf 38931429 47550905) (.lf 44099317 53924634)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39006932 47516048) (.lf 44184843 53902139)) (.spT (.lf 39064099 47485104) (.lf 44249599 53880554))) (.spC (.spT (.lf 38967283 47472558) (.lf 44336108 53880511)) (.spT (.lf 39043465 47460030) (.lf 44422787 53880511)))) (.spC (.spC (.spT (.lf 39100631 47429055) (.lf 44487829 53858937)) (.spT (.lf 39177074 47416485) (.lf 44574804 53858937))) (.spC (.spT (.lf 39253667 47403847) (.lf 44661950 53858894)) (.spT (.lf 39330409 47391227) (.lf 44749265 53858894))))) (.spC (.spC (.spC (.spT (.lf 39407312 47378325) (.lf 44836764 53858639)) (.spT (.lf 39484355 47365656) (.lf 44924421 53858639))) (.spC (.spT (.lf 39561548 47352962) (.lf 45012250 53858639)) (.spT (.lf 39638892 47340243) (.lf 45100251 53858639)))) (.spC (.spC (.spT (.lf 39716389 47327499) (.lf 45188425 53858639)) (.spT (.lf 39794036 47314731) (.lf 45276770 53858639))) (.spC (.spT (.lf 39871835 47301894) (.lf 45365287 53858596)) (.spT (.lf 39949785 47311248) (.lf 45453978 53880768))))))) = true) ∧
    (evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 63377817 79613244) (.lf 73084330 92174613)) (.spT (.lf 63657014 79557908) (.lf 73406287 92174613))) (.spC (.spT (.lf 63617874 79508261) (.lf 73693103 92174263)) (.spT (.lf 63929421 79482322) (.lf 74053989 92210351)))) (.spC (.spC (.spT (.lf 64242951 79456416) (.lf 74417174 92246868)) (.spT (.lf 64525821 79472914) (.lf 74744842 92319683))) (.spC (.spT (.lf 64810356 79745967) (.lf 75074440 92356127)) (.spT (.lf 65127433 79721002) (.lf 75441732 92392856))))) (.spC (.spC (.spC (.spT (.lf 65295304 79619116) (.lf 75807700 92500503)) (.spT (.lf 65465967 79667360) (.lf 76178580 92611767))) (.spC (.spT (.lf 65786067 79828048) (.lf 76551060 92686234)) (.spT (.lf 66108232 79840056) (.lf 76925943 92761210)))) (.spC (.spC (.spT (.lf 66430310 79927360) (.lf 77300724 92911466)) (.spT (.lf 66755630 79939486) (.lf 77679278 92987177))) (.spC (.spT (.lf 67148123 80015159) (.lf 78135997 93139565)) (.spT (.lf 67476958 80103945) (.lf 78518642 93292623)))))) = true) ∧
    (evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 113299604 142634232) (.lf 133049077 167840796)) (.spT (.lf 114261194 143016622) (.lf 134486738 168232885))) (.spC (.spT (.lf 115496456 143139198) (.lf 135940657 168628071)) (.spT (.lf 116474854 143397672) (.lf 137408122 169161695)))) (.spC (.spC (.spT (.lf 117840957 144165550) (.lf 139019747 169688707)) (.spT (.lf 119230045 144410934) (.lf 140658486 170234953))) (.spC (.spT (.lf 120635604 144935590) (.lf 142316658 171064039)) (.spT (.lf 122057635 145749271) (.lf 143994261 171623240))))) = true) ∧
    (evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 213552223 268942869) (.lf 253098931 319364922)) (.spT (.lf 218616703 271260181) (.lf 259101278 321865900))) (.spC (.spT (.lf 224212953 273557775) (.lf 265733870 324420898)) (.spT (.lf 229984772 275405661) (.lf 272574544 327578133)))) = true) ∧
    (evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 414179922 522235717) (.lf 414179922 522235717)) (.lf 568896784 721157397)) (.spT (.spC (.lf 437603430 531726061) (.lf 437603430 531726061)) (.lf 599678774 734320241))) = true) ∧
    (evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 720640157 918531131) (.lf 795189139 1016376670)) (.lf 814273678 1024328561)) (.lf 1108316951 1406961794)) = true) ∧
    (evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1387059640 1775767081) (.lf 1648993649 2132949821)) (.spT (.lf 2008882318 2625320816) (.lf 2122666668 2782264747))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B9_sub_82, c4_B9_sub_83, c4_B9_sub_84, c4_B9_sub_85, c4_B9_sub_86, c4_B9_sub_87, c4_B9_sub_88, c4_B9_sub_89, c4_B9_bot_s2_0⟩
