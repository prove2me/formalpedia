-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P05_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:50:45.740471+00:00
-- url     : https://prove2.me/submissions/216d5262-b9d3-4317-9b77-3ffd9eaf936c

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

private theorem c4_B2b_sub_107_p0 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16801131 16801131) (.lf 18869226 20096860)) (.spT (.lf 16781473 16781473) (.lf 18850772 20078406))) (.lf 29967822 31958967)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p1 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16762020 16762020) (.lf 18841545 20063773)) (.spT (.lf 16742770 16742770) (.lf 18823091 20036092))) (.lf 29967822 31935108)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p2 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16723721 16723721) (.lf 18810639 20021028)) (.spT (.lf 16704872 16704872) (.lf 18801463 20002676))) (.lf 30048582 32003757)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p3 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16686222 16686222) (.lf 18792288 19988188)) (.spT (.lf 16667767 16667767) (.lf 18783116 19969845))) (.lf 30033917 31965069)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p4 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16649508 16649508) (.lf 18773958 19948981)) (.spT (.lf 16631441 16631441) (.lf 18755624 19930647))) (.lf 30019273 31938356)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p5 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16613567 16613567) (.lf 18746457 19915989)) (.spT (.lf 16595882 16595882) (.lf 18737290 19897655))) (.lf 30019273 31914532)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p6 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16578386 16578386) (.lf 18718956 19876576)) (.spT (.lf 16561077 16561077) (.lf 18718956 19858242))) (.lf 30019273 31902619)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p7 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16543954 16543954) (.lf 18706002 19844622)) (.spT (.lf 16527015 16527015) (.lf 18696886 19826390))) (.lf 30099868 31875863)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p8 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16510259 16510259) (.lf 18687779 19811789)) (.spT (.lf 15833086 16802052) (.lf 18678663 19793557))) (.lf 30099882 31899778)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p9 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15825358 16718678) (.lf 18669547 19781650)) (.spT (.lf 15817631 16701941) (.lf 18660431 19763418))) (.lf 30099882 31887871)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p10 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15805173 16687049) (.lf 18645734 19746115)) (.spT (.lf 15797459 16670343) (.lf 18636634 19727915))) (.lf 30132795 31908721)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p11 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15719914 16660039) (.lf 18631009 19716689)) (.spT (.lf 15712246 16643353) (.lf 18621921 19698512))) (.lf 30132795 31884919)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p12 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15704577 16632943) (.lf 18612833 19686611)) (.spT (.lf 15696909 16616258) (.lf 18603744 19668435))) (.lf 30132795 31873018)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p13 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15696909 16604357) (.lf 18603744 19656534)) (.spT (.lf 15689241 16587671) (.lf 18594656 19638357))) (.lf 30132795 31861117)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p14 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15679713 16581514) (.lf 18583364 19630347)) (.spT (.lf 15672061 16564863) (.lf 18574294 19612208))) (.spC (.lf 30195135 31899818) (.lf 30195135 31899818))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_107_p15 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15664409 16554450) (.lf 18565225 19600307)) (.spT (.lf 15664409 16545381) (.lf 18565225 19591238))) (.spC (.lf 30195135 31887917) (.lf 30195135 31887917))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_107 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16801131 16801131) (.lf 18869226 20096860)) (.spT (.lf 16781473 16781473) (.lf 18850772 20078406))) (.lf 29967822 31958967)) (.spT (.spC (.spT (.lf 16762020 16762020) (.lf 18841545 20063773)) (.spT (.lf 16742770 16742770) (.lf 18823091 20036092))) (.lf 29967822 31935108))) (.spC (.spT (.spC (.spT (.lf 16723721 16723721) (.lf 18810639 20021028)) (.spT (.lf 16704872 16704872) (.lf 18801463 20002676))) (.lf 30048582 32003757)) (.spT (.spC (.spT (.lf 16686222 16686222) (.lf 18792288 19988188)) (.spT (.lf 16667767 16667767) (.lf 18783116 19969845))) (.lf 30033917 31965069)))) (.spC (.spC (.spT (.spC (.spT (.lf 16649508 16649508) (.lf 18773958 19948981)) (.spT (.lf 16631441 16631441) (.lf 18755624 19930647))) (.lf 30019273 31938356)) (.spT (.spC (.spT (.lf 16613567 16613567) (.lf 18746457 19915989)) (.spT (.lf 16595882 16595882) (.lf 18737290 19897655))) (.lf 30019273 31914532))) (.spC (.spT (.spC (.spT (.lf 16578386 16578386) (.lf 18718956 19876576)) (.spT (.lf 16561077 16561077) (.lf 18718956 19858242))) (.lf 30019273 31902619)) (.spT (.spC (.spT (.lf 16543954 16543954) (.lf 18706002 19844622)) (.spT (.lf 16527015 16527015) (.lf 18696886 19826390))) (.lf 30099868 31875863))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16510259 16510259) (.lf 18687779 19811789)) (.spT (.lf 15833086 16802052) (.lf 18678663 19793557))) (.lf 30099882 31899778)) (.spT (.spC (.spT (.lf 15825358 16718678) (.lf 18669547 19781650)) (.spT (.lf 15817631 16701941) (.lf 18660431 19763418))) (.lf 30099882 31887871))) (.spC (.spT (.spC (.spT (.lf 15805173 16687049) (.lf 18645734 19746115)) (.spT (.lf 15797459 16670343) (.lf 18636634 19727915))) (.lf 30132795 31908721)) (.spT (.spC (.spT (.lf 15719914 16660039) (.lf 18631009 19716689)) (.spT (.lf 15712246 16643353) (.lf 18621921 19698512))) (.lf 30132795 31884919)))) (.spC (.spC (.spT (.spC (.spT (.lf 15704577 16632943) (.lf 18612833 19686611)) (.spT (.lf 15696909 16616258) (.lf 18603744 19668435))) (.lf 30132795 31873018)) (.spT (.spC (.spT (.lf 15696909 16604357) (.lf 18603744 19656534)) (.spT (.lf 15689241 16587671) (.lf 18594656 19638357))) (.lf 30132795 31861117))) (.spC (.spT (.spC (.spT (.lf 15679713 16581514) (.lf 18583364 19630347)) (.spT (.lf 15672061 16564863) (.lf 18574294 19612208))) (.spC (.lf 30195135 31899818) (.lf 30195135 31899818))) (.spT (.spC (.spT (.lf 15664409 16554450) (.lf 18565225 19600307)) (.spT (.lf 15664409 16545381) (.lf 18565225 19591238))) (.spC (.lf 30195135 31887917) (.lf 30195135 31887917))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) c4_B2b_sub_107_p0 c4_B2b_sub_107_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) c4_B2b_sub_107_p2 c4_B2b_sub_107_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) c4_B2b_sub_107_p4 c4_B2b_sub_107_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) c4_B2b_sub_107_p6 c4_B2b_sub_107_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) c4_B2b_sub_107_p8 c4_B2b_sub_107_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) c4_B2b_sub_107_p10 c4_B2b_sub_107_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) c4_B2b_sub_107_p12 c4_B2b_sub_107_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) c4_B2b_sub_107_p14 c4_B2b_sub_107_p15))))

private theorem c4_B2b_sub_108_p0 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42867686 42867686) (.lf 46087252 49713709)) (.spT (.lf 42868211 42868211) (.lf 46109767 49713709))) (.spC (.spT (.lf 42870325 42870325) (.lf 46154796 49713709)) (.spT (.lf 42874003 42874003) (.lf 46177343 49713709)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_108_p1 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42879220 42879220) (.lf 46222460 49713709)) (.spT (.lf 42885953 42885953) (.lf 46245030 49713709))) (.spC (.spT (.lf 42894178 42894178) (.lf 46290235 49713709)) (.spT (.lf 42903874 42903874) (.lf 46312838 49713709)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_108_p2 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42915019 42915019) (.lf 46357879 49736290)) (.spT (.lf 42927594 42927594) (.lf 46403172 49736290))) (.spC (.spT (.lf 42941577 42941577) (.lf 46448532 49758958)) (.spT (.lf 42956949 42956949) (.lf 46471212 49758958)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_108_p3 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42973693 42973693) (.lf 46516638 49781638)) (.spT (.lf 42991790 42991790) (.lf 46562087 49781638))) (.spC (.spT (.lf 43011223 43011223) (.lf 46607580 49804363)) (.spT (.lf 43031975 43031975) (.lf 46653118 49827131)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_108_p4 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43054029 43054029) (.lf 46720904 49849484)) (.spT (.lf 43077371 43077371) (.lf 46766552 49872309))) (.spC (.spT (.lf 43101985 43101985) (.lf 46812245 49895155)) (.spT (.lf 43127856 43127856) (.lf 46857982 49918024)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_108_p5 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43154971 43154971) (.lf 46926533 49940837)) (.spT (.lf 43183315 43183315) (.lf 46972382 49963761))) (.spC (.spT (.lf 43212876 43212876) (.lf 47041268 50009678)) (.spT (.lf 43243641 43243641) (.lf 47087229 50032658)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_108_p6 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43275598 43275598) (.lf 47155995 50055237)) (.spT (.lf 43308734 43308734) (.lf 47225138 50101333))) (.spC (.spT (.lf 43343039 43343039) (.lf 47271279 50124403)) (.spT (.lf 43378502 43378502) (.lf 47340558 50170589)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_108_p7 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43415111 43415111) (.lf 47409905 50193682)) (.spT (.lf 43452857 43452857) (.lf 47479387 50240003))) (.spC (.spT (.lf 43491731 43491731) (.lf 47549073 50286438)) (.spT (.lf 43531721 43531721) (.lf 47595531 50309667)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_108 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42867686 42867686) (.lf 46087252 49713709)) (.spT (.lf 42868211 42868211) (.lf 46109767 49713709))) (.spC (.spT (.lf 42870325 42870325) (.lf 46154796 49713709)) (.spT (.lf 42874003 42874003) (.lf 46177343 49713709)))) (.spC (.spC (.spT (.lf 42879220 42879220) (.lf 46222460 49713709)) (.spT (.lf 42885953 42885953) (.lf 46245030 49713709))) (.spC (.spT (.lf 42894178 42894178) (.lf 46290235 49713709)) (.spT (.lf 42903874 42903874) (.lf 46312838 49713709))))) (.spC (.spC (.spC (.spT (.lf 42915019 42915019) (.lf 46357879 49736290)) (.spT (.lf 42927594 42927594) (.lf 46403172 49736290))) (.spC (.spT (.lf 42941577 42941577) (.lf 46448532 49758958)) (.spT (.lf 42956949 42956949) (.lf 46471212 49758958)))) (.spC (.spC (.spT (.lf 42973693 42973693) (.lf 46516638 49781638)) (.spT (.lf 42991790 42991790) (.lf 46562087 49781638))) (.spC (.spT (.lf 43011223 43011223) (.lf 46607580 49804363)) (.spT (.lf 43031975 43031975) (.lf 46653118 49827131)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43054029 43054029) (.lf 46720904 49849484)) (.spT (.lf 43077371 43077371) (.lf 46766552 49872309))) (.spC (.spT (.lf 43101985 43101985) (.lf 46812245 49895155)) (.spT (.lf 43127856 43127856) (.lf 46857982 49918024)))) (.spC (.spC (.spT (.lf 43154971 43154971) (.lf 46926533 49940837)) (.spT (.lf 43183315 43183315) (.lf 46972382 49963761))) (.spC (.spT (.lf 43212876 43212876) (.lf 47041268 50009678)) (.spT (.lf 43243641 43243641) (.lf 47087229 50032658))))) (.spC (.spC (.spC (.spT (.lf 43275598 43275598) (.lf 47155995 50055237)) (.spT (.lf 43308734 43308734) (.lf 47225138 50101333))) (.spC (.spT (.lf 43343039 43343039) (.lf 47271279 50124403)) (.spT (.lf 43378502 43378502) (.lf 47340558 50170589)))) (.spC (.spC (.spT (.lf 43415111 43415111) (.lf 47409905 50193682)) (.spT (.lf 43452857 43452857) (.lf 47479387 50240003))) (.spC (.spT (.lf 43491731 43491731) (.lf 47549073 50286438)) (.spT (.lf 43531721 43531721) (.lf 47595531 50309667))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B2b_sub_108_p0 c4_B2b_sub_108_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B2b_sub_108_p2 c4_B2b_sub_108_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B2b_sub_108_p4 c4_B2b_sub_108_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B2b_sub_108_p6 c4_B2b_sub_108_p7)))

private theorem c4_B2b_sub_109_p0 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 71043803 71043803) (.lf 78097193 84402454)) (.spT (.lf 71170398 71170398) (.lf 78326441 84555287))) (.spC (.spT (.lf 71305405 71305405) (.lf 78594309 84670023)) (.spT (.lf 71448605 71448605) (.lf 78824790 84823677)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_109_p1 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 71599795 71599795) (.lf 79055771 84977451)) (.spT (.lf 71758786 71758786) (.lf 79326378 85132083))) (.spC (.spT (.lf 71925406 71925406) (.lf 79597969 85287132)) (.spT (.lf 72099492 72099492) (.lf 79831394 85442749)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_109_p2 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 72280895 72280895) (.lf 80105195 85636598)) (.spT (.lf 72469477 72469477) (.lf 80379528 85832550))) (.spC (.spT (.lf 72665112 72665112) (.lf 80694396 86029232)) (.spT (.lf 72867683 72867683) (.lf 80970611 86226529)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_109_p3 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 73077081 73077081) (.lf 81284447 86462908)) (.spT (.lf 73293209 73293209) (.lf 81602585 86661745))) (.spC (.spT (.lf 73515976 73515976) (.lf 81962677 86901754)) (.spT (.lf 73745301 73745301) (.lf 82243234 87142231)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_109 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 71043803 71043803) (.lf 78097193 84402454)) (.spT (.lf 71170398 71170398) (.lf 78326441 84555287))) (.spC (.spT (.lf 71305405 71305405) (.lf 78594309 84670023)) (.spT (.lf 71448605 71448605) (.lf 78824790 84823677)))) (.spC (.spC (.spT (.lf 71599795 71599795) (.lf 79055771 84977451)) (.spT (.lf 71758786 71758786) (.lf 79326378 85132083))) (.spC (.spT (.lf 71925406 71925406) (.lf 79597969 85287132)) (.spT (.lf 72099492 72099492) (.lf 79831394 85442749))))) (.spC (.spC (.spC (.spT (.lf 72280895 72280895) (.lf 80105195 85636598)) (.spT (.lf 72469477 72469477) (.lf 80379528 85832550))) (.spC (.spT (.lf 72665112 72665112) (.lf 80694396 86029232)) (.spT (.lf 72867683 72867683) (.lf 80970611 86226529)))) (.spC (.spC (.spT (.lf 73077081 73077081) (.lf 81284447 86462908)) (.spT (.lf 73293209 73293209) (.lf 81602585 86661745))) (.spC (.spT (.lf 73515976 73515976) (.lf 81962677 86901754)) (.spT (.lf 73745301 73745301) (.lf 82243234 87142231)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B2b_sub_109_p0 c4_B2b_sub_109_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B2b_sub_109_p2 c4_B2b_sub_109_p3))

private theorem c4_B2b_sub_110_p0 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 120950416 130753765) (.lf 120950416 130753765)) (.lf 172759103 172759103)) (.spT (.lf 121899046 131406493) (.lf 143147504 154891630))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_110_p1 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 122913911 132052627) (.lf 144339271 155733289)) (.spT (.lf 123938696 132704663) (.lf 176448189 176448189))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_110_p2 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 125024939 133345738) (.lf 177799494 177799494)) (.spT (.lf 126129183 134141559) (.lf 179208873 179208873))) (.spC (.spT (.lf 127244317 134943523) (.lf 180675154 180675154)) (.spT (.lf 128027916 135851994) (.lf 182197435 182197435)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_110 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 120950416 130753765) (.lf 120950416 130753765)) (.lf 172759103 172759103)) (.spT (.lf 121899046 131406493) (.lf 143147504 154891630))) (.spC (.spT (.lf 122913911 132052627) (.lf 144339271 155733289)) (.spT (.lf 123938696 132704663) (.lf 176448189 176448189)))) (.spC (.spC (.spT (.lf 125024939 133345738) (.lf 177799494 177799494)) (.spT (.lf 126129183 134141559) (.lf 179208873 179208873))) (.spC (.spT (.lf 127244317 134943523) (.lf 180675154 180675154)) (.spT (.lf 128027916 135851994) (.lf 182197435 182197435))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B2b_sub_110_p0 c4_B2b_sub_110_p1) c4_B2b_sub_110_p2)

private theorem c4_B2b_sub_111_p0 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 217938245 217938245) (.lf 226307185 247120922)) (.lf 227194664 248230271)) (.lf 332152945 332152945)) (.spT (.spC (.spT (.lf 221146691 221146691) (.lf 230430465 250021607)) (.lf 231447569 250812688)) (.lf 337500371 337500371))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_111_p1 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 224655138 224655138) (.lf 234861989 253230943)) (.lf 236246244 254153780)) (.lf 343277911 343277911)) (.spT (.spC (.spT (.lf 228448863 228448863) (.lf 239485720 256865381)) (.lf 241134097 257571829)) (.lf 349469122 349469122))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_111 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 217938245 217938245) (.lf 226307185 247120922)) (.lf 227194664 248230271)) (.lf 332152945 332152945)) (.spT (.spC (.spT (.lf 221146691 221146691) (.lf 230430465 250021607)) (.lf 231447569 250812688)) (.lf 337500371 337500371))) (.spC (.spT (.spC (.spT (.lf 224655138 224655138) (.lf 234861989 253230943)) (.lf 236246244 254153780)) (.lf 343277911 343277911)) (.spT (.spC (.spT (.lf 228448863 228448863) (.lf 239485720 256865381)) (.lf 241134097 257571829)) (.lf 349469122 349469122)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B2b_sub_111_p0 c4_B2b_sub_111_p1)

private theorem c4_B2b_sub_112_p0 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 394428148 434950928) (.lf 435231060 481704265)) (.spT (.lf 401356311 440047932) (.lf 443832465 487725248))) (.lf 603500015 671859015)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_112_p1 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 410142417 446768555) (.lf 452570943 494500646)) (.spT (.lf 418059334 452791840) (.lf 463303851 501655918))) (.lf 627543840 692231283)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_112 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 394428148 434950928) (.lf 435231060 481704265)) (.spT (.lf 401356311 440047932) (.lf 443832465 487725248))) (.lf 603500015 671859015)) (.spT (.spC (.spT (.lf 410142417 446768555) (.lf 452570943 494500646)) (.spT (.lf 418059334 452791840) (.lf 463303851 501655918))) (.lf 627543840 692231283))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B2b_sub_112_p0 c4_B2b_sub_112_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16801131 16801131) (.lf 18869226 20096860)) (.spT (.lf 16781473 16781473) (.lf 18850772 20078406))) (.lf 29967822 31958967)) (.spT (.spC (.spT (.lf 16762020 16762020) (.lf 18841545 20063773)) (.spT (.lf 16742770 16742770) (.lf 18823091 20036092))) (.lf 29967822 31935108))) (.spC (.spT (.spC (.spT (.lf 16723721 16723721) (.lf 18810639 20021028)) (.spT (.lf 16704872 16704872) (.lf 18801463 20002676))) (.lf 30048582 32003757)) (.spT (.spC (.spT (.lf 16686222 16686222) (.lf 18792288 19988188)) (.spT (.lf 16667767 16667767) (.lf 18783116 19969845))) (.lf 30033917 31965069)))) (.spC (.spC (.spT (.spC (.spT (.lf 16649508 16649508) (.lf 18773958 19948981)) (.spT (.lf 16631441 16631441) (.lf 18755624 19930647))) (.lf 30019273 31938356)) (.spT (.spC (.spT (.lf 16613567 16613567) (.lf 18746457 19915989)) (.spT (.lf 16595882 16595882) (.lf 18737290 19897655))) (.lf 30019273 31914532))) (.spC (.spT (.spC (.spT (.lf 16578386 16578386) (.lf 18718956 19876576)) (.spT (.lf 16561077 16561077) (.lf 18718956 19858242))) (.lf 30019273 31902619)) (.spT (.spC (.spT (.lf 16543954 16543954) (.lf 18706002 19844622)) (.spT (.lf 16527015 16527015) (.lf 18696886 19826390))) (.lf 30099868 31875863))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16510259 16510259) (.lf 18687779 19811789)) (.spT (.lf 15833086 16802052) (.lf 18678663 19793557))) (.lf 30099882 31899778)) (.spT (.spC (.spT (.lf 15825358 16718678) (.lf 18669547 19781650)) (.spT (.lf 15817631 16701941) (.lf 18660431 19763418))) (.lf 30099882 31887871))) (.spC (.spT (.spC (.spT (.lf 15805173 16687049) (.lf 18645734 19746115)) (.spT (.lf 15797459 16670343) (.lf 18636634 19727915))) (.lf 30132795 31908721)) (.spT (.spC (.spT (.lf 15719914 16660039) (.lf 18631009 19716689)) (.spT (.lf 15712246 16643353) (.lf 18621921 19698512))) (.lf 30132795 31884919)))) (.spC (.spC (.spT (.spC (.spT (.lf 15704577 16632943) (.lf 18612833 19686611)) (.spT (.lf 15696909 16616258) (.lf 18603744 19668435))) (.lf 30132795 31873018)) (.spT (.spC (.spT (.lf 15696909 16604357) (.lf 18603744 19656534)) (.spT (.lf 15689241 16587671) (.lf 18594656 19638357))) (.lf 30132795 31861117))) (.spC (.spT (.spC (.spT (.lf 15679713 16581514) (.lf 18583364 19630347)) (.spT (.lf 15672061 16564863) (.lf 18574294 19612208))) (.spC (.lf 30195135 31899818) (.lf 30195135 31899818))) (.spT (.spC (.spT (.lf 15664409 16554450) (.lf 18565225 19600307)) (.spT (.lf 15664409 16545381) (.lf 18565225 19591238))) (.spC (.lf 30195135 31887917) (.lf 30195135 31887917))))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42867686 42867686) (.lf 46087252 49713709)) (.spT (.lf 42868211 42868211) (.lf 46109767 49713709))) (.spC (.spT (.lf 42870325 42870325) (.lf 46154796 49713709)) (.spT (.lf 42874003 42874003) (.lf 46177343 49713709)))) (.spC (.spC (.spT (.lf 42879220 42879220) (.lf 46222460 49713709)) (.spT (.lf 42885953 42885953) (.lf 46245030 49713709))) (.spC (.spT (.lf 42894178 42894178) (.lf 46290235 49713709)) (.spT (.lf 42903874 42903874) (.lf 46312838 49713709))))) (.spC (.spC (.spC (.spT (.lf 42915019 42915019) (.lf 46357879 49736290)) (.spT (.lf 42927594 42927594) (.lf 46403172 49736290))) (.spC (.spT (.lf 42941577 42941577) (.lf 46448532 49758958)) (.spT (.lf 42956949 42956949) (.lf 46471212 49758958)))) (.spC (.spC (.spT (.lf 42973693 42973693) (.lf 46516638 49781638)) (.spT (.lf 42991790 42991790) (.lf 46562087 49781638))) (.spC (.spT (.lf 43011223 43011223) (.lf 46607580 49804363)) (.spT (.lf 43031975 43031975) (.lf 46653118 49827131)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43054029 43054029) (.lf 46720904 49849484)) (.spT (.lf 43077371 43077371) (.lf 46766552 49872309))) (.spC (.spT (.lf 43101985 43101985) (.lf 46812245 49895155)) (.spT (.lf 43127856 43127856) (.lf 46857982 49918024)))) (.spC (.spC (.spT (.lf 43154971 43154971) (.lf 46926533 49940837)) (.spT (.lf 43183315 43183315) (.lf 46972382 49963761))) (.spC (.spT (.lf 43212876 43212876) (.lf 47041268 50009678)) (.spT (.lf 43243641 43243641) (.lf 47087229 50032658))))) (.spC (.spC (.spC (.spT (.lf 43275598 43275598) (.lf 47155995 50055237)) (.spT (.lf 43308734 43308734) (.lf 47225138 50101333))) (.spC (.spT (.lf 43343039 43343039) (.lf 47271279 50124403)) (.spT (.lf 43378502 43378502) (.lf 47340558 50170589)))) (.spC (.spC (.spT (.lf 43415111 43415111) (.lf 47409905 50193682)) (.spT (.lf 43452857 43452857) (.lf 47479387 50240003))) (.spC (.spT (.lf 43491731 43491731) (.lf 47549073 50286438)) (.spT (.lf 43531721 43531721) (.lf 47595531 50309667))))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 71043803 71043803) (.lf 78097193 84402454)) (.spT (.lf 71170398 71170398) (.lf 78326441 84555287))) (.spC (.spT (.lf 71305405 71305405) (.lf 78594309 84670023)) (.spT (.lf 71448605 71448605) (.lf 78824790 84823677)))) (.spC (.spC (.spT (.lf 71599795 71599795) (.lf 79055771 84977451)) (.spT (.lf 71758786 71758786) (.lf 79326378 85132083))) (.spC (.spT (.lf 71925406 71925406) (.lf 79597969 85287132)) (.spT (.lf 72099492 72099492) (.lf 79831394 85442749))))) (.spC (.spC (.spC (.spT (.lf 72280895 72280895) (.lf 80105195 85636598)) (.spT (.lf 72469477 72469477) (.lf 80379528 85832550))) (.spC (.spT (.lf 72665112 72665112) (.lf 80694396 86029232)) (.spT (.lf 72867683 72867683) (.lf 80970611 86226529)))) (.spC (.spC (.spT (.lf 73077081 73077081) (.lf 81284447 86462908)) (.spT (.lf 73293209 73293209) (.lf 81602585 86661745))) (.spC (.spT (.lf 73515976 73515976) (.lf 81962677 86901754)) (.spT (.lf 73745301 73745301) (.lf 82243234 87142231)))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 120950416 130753765) (.lf 120950416 130753765)) (.lf 172759103 172759103)) (.spT (.lf 121899046 131406493) (.lf 143147504 154891630))) (.spC (.spT (.lf 122913911 132052627) (.lf 144339271 155733289)) (.spT (.lf 123938696 132704663) (.lf 176448189 176448189)))) (.spC (.spC (.spT (.lf 125024939 133345738) (.lf 177799494 177799494)) (.spT (.lf 126129183 134141559) (.lf 179208873 179208873))) (.spC (.spT (.lf 127244317 134943523) (.lf 180675154 180675154)) (.spT (.lf 128027916 135851994) (.lf 182197435 182197435))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 217938245 217938245) (.lf 226307185 247120922)) (.lf 227194664 248230271)) (.lf 332152945 332152945)) (.spT (.spC (.spT (.lf 221146691 221146691) (.lf 230430465 250021607)) (.lf 231447569 250812688)) (.lf 337500371 337500371))) (.spC (.spT (.spC (.spT (.lf 224655138 224655138) (.lf 234861989 253230943)) (.lf 236246244 254153780)) (.lf 343277911 343277911)) (.spT (.spC (.spT (.lf 228448863 228448863) (.lf 239485720 256865381)) (.lf 241134097 257571829)) (.lf 349469122 349469122)))) = true) ∧
    (evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 394428148 434950928) (.lf 435231060 481704265)) (.spT (.lf 401356311 440047932) (.lf 443832465 487725248))) (.lf 603500015 671859015)) (.spT (.spC (.spT (.lf 410142417 446768555) (.lf 452570943 494500646)) (.spT (.lf 418059334 452791840) (.lf 463303851 501655918))) (.lf 627543840 692231283))) = true) :=
  ⟨c4_B2b_sub_107, c4_B2b_sub_108, c4_B2b_sub_109, c4_B2b_sub_110, c4_B2b_sub_111, c4_B2b_sub_112⟩
