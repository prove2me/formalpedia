-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P06_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:26:10.600006+00:00
-- url     : https://prove2.me/submissions/d9782d33-e412-4666-9472-44016057a93a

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_126_p0 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42263503 42263503) (.lf 45992952 48894848)) (.spT (.lf 42264021 42264021) (.lf 46015421 48872379))) (.spC (.spT (.lf 42266105 42266105) (.lf 46037889 48872357)) (.spT (.lf 42269731 42269731) (.lf 46082870 48894848)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_126_p1 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42274875 42274875) (.lf 46105339 48894848)) (.spT (.lf 42281512 42281512) (.lf 46127851 48894848))) (.spC (.spT (.lf 42289622 42289622) (.lf 46172942 48917382)) (.spT (.lf 42299181 42299181) (.lf 46195487 48917382)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_126_p2 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42310169 42310169) (.lf 46240623 48917393)) (.spT (.lf 42322566 42322566) (.lf 46263212 48939983))) (.spC (.spT (.lf 42336352 42336352) (.lf 46308391 48962583)) (.spT (.lf 42351508 42351508) (.lf 46353636 48962583)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_126_p3 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42368016 42368016) (.lf 46398892 48985206)) (.spT (.lf 42385858 42385858) (.lf 46421548 49007862))) (.spC (.spT (.lf 42405017 42405017) (.lf 46466904 49030562)) (.spT (.lf 42425476 42425476) (.lf 46512304 49053262)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_126_p4 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42447220 42447220) (.lf 46556696 49075125)) (.spT (.lf 42470233 42470233) (.lf 46624927 49097868))) (.spC (.spT (.lf 42494500 42494500) (.lf 46670471 49120623)) (.spT (.lf 42520006 42520006) (.lf 46716069 49143423)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_126_p5 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42546739 42546739) (.lf 46761613 49166144)) (.spT (.lf 42574684 42574684) (.lf 46807323 49211855))) (.spC (.spT (.lf 42603828 42603828) (.lf 46875933 49234732)) (.spT (.lf 42634159 42634159) (.lf 46921733 49257632)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_126_p6 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42665666 42665666) (.lf 46990246 49303266)) (.spT (.lf 42698335 42698335) (.lf 47036157 49326222))) (.spC (.spT (.lf 42732157 42732157) (.lf 47105137 49372178)) (.spT (.lf 42767119 42767119) (.lf 47151160 49418202)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_126_p7 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42803213 42803213) (.lf 47220376 49441259)) (.spT (.lf 42840427 42840427) (.lf 47289614 49487417))) (.spC (.spT (.lf 42878752 42878752) (.lf 47335818 49533621)) (.spT (.lf 42918179 42918179) (.lf 47405191 49579870)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_126 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42263503 42263503) (.lf 45992952 48894848)) (.spT (.lf 42264021 42264021) (.lf 46015421 48872379))) (.spC (.spT (.lf 42266105 42266105) (.lf 46037889 48872357)) (.spT (.lf 42269731 42269731) (.lf 46082870 48894848)))) (.spC (.spC (.spT (.lf 42274875 42274875) (.lf 46105339 48894848)) (.spT (.lf 42281512 42281512) (.lf 46127851 48894848))) (.spC (.spT (.lf 42289622 42289622) (.lf 46172942 48917382)) (.spT (.lf 42299181 42299181) (.lf 46195487 48917382))))) (.spC (.spC (.spC (.spT (.lf 42310169 42310169) (.lf 46240623 48917393)) (.spT (.lf 42322566 42322566) (.lf 46263212 48939983))) (.spC (.spT (.lf 42336352 42336352) (.lf 46308391 48962583)) (.spT (.lf 42351508 42351508) (.lf 46353636 48962583)))) (.spC (.spC (.spT (.lf 42368016 42368016) (.lf 46398892 48985206)) (.spT (.lf 42385858 42385858) (.lf 46421548 49007862))) (.spC (.spT (.lf 42405017 42405017) (.lf 46466904 49030562)) (.spT (.lf 42425476 42425476) (.lf 46512304 49053262)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42447220 42447220) (.lf 46556696 49075125)) (.spT (.lf 42470233 42470233) (.lf 46624927 49097868))) (.spC (.spT (.lf 42494500 42494500) (.lf 46670471 49120623)) (.spT (.lf 42520006 42520006) (.lf 46716069 49143423)))) (.spC (.spC (.spT (.lf 42546739 42546739) (.lf 46761613 49166144)) (.spT (.lf 42574684 42574684) (.lf 46807323 49211855))) (.spC (.spT (.lf 42603828 42603828) (.lf 46875933 49234732)) (.spT (.lf 42634159 42634159) (.lf 46921733 49257632))))) (.spC (.spC (.spC (.spT (.lf 42665666 42665666) (.lf 46990246 49303266)) (.spT (.lf 42698335 42698335) (.lf 47036157 49326222))) (.spC (.spT (.lf 42732157 42732157) (.lf 47105137 49372178)) (.spT (.lf 42767119 42767119) (.lf 47151160 49418202)))) (.spC (.spC (.spT (.lf 42803213 42803213) (.lf 47220376 49441259)) (.spT (.lf 42840427 42840427) (.lf 47289614 49487417))) (.spC (.spT (.lf 42878752 42878752) (.lf 47335818 49533621)) (.spT (.lf 42918179 42918179) (.lf 47405191 49579870))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B2a_sub_126_p0 c4_B2a_sub_126_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B2a_sub_126_p2 c4_B2a_sub_126_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B2a_sub_126_p4 c4_B2a_sub_126_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B2a_sub_126_p6 c4_B2a_sub_126_p7)))

private theorem c4_B2a_sub_127_p0 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70042502 70042502) (.lf 77940843 83000917)) (.spT (.lf 70167313 70167313) (.lf 78131314 83153294))) (.spC (.spT (.lf 70300417 70300417) (.lf 78360551 83268025)) (.spT (.lf 70441599 70441599) (.lf 78590460 83421297)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_127_p1 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70590658 70590658) (.lf 78859595 83575026)) (.spT (.lf 70747408 70747408) (.lf 79090855 83767742))) (.spC (.spT (.lf 70911680 70911680) (.lf 79361451 83922255)) (.spT (.lf 71083312 71083312) (.lf 79555489 84116293)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_127_p2 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 71262158 71262158) (.lf 79865595 84309909)) (.spT (.lf 71448083 71448083) (.lf 80100034 84505275))) (.spC (.spT (.lf 71640960 71640960) (.lf 80413156 84700985)) (.spT (.lf 71840676 71840676) (.lf 80688543 84937032)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_127_p3 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 72047123 72047123) (.lf 81043398 85173591)) (.spT (.lf 72260204 72260204) (.lf 81281062 85371644))) (.spC (.spT (.lf 72479832 72479832) (.lf 81639112 85610240)) (.spT (.lf 72705925 72705925) (.lf 81918561 85849768)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_127 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 70042502 70042502) (.lf 77940843 83000917)) (.spT (.lf 70167313 70167313) (.lf 78131314 83153294))) (.spC (.spT (.lf 70300417 70300417) (.lf 78360551 83268025)) (.spT (.lf 70441599 70441599) (.lf 78590460 83421297)))) (.spC (.spC (.spT (.lf 70590658 70590658) (.lf 78859595 83575026)) (.spT (.lf 70747408 70747408) (.lf 79090855 83767742))) (.spC (.spT (.lf 70911680 70911680) (.lf 79361451 83922255)) (.spT (.lf 71083312 71083312) (.lf 79555489 84116293))))) (.spC (.spC (.spC (.spT (.lf 71262158 71262158) (.lf 79865595 84309909)) (.spT (.lf 71448083 71448083) (.lf 80100034 84505275))) (.spC (.spT (.lf 71640960 71640960) (.lf 80413156 84700985)) (.spT (.lf 71840676 71840676) (.lf 80688543 84937032)))) (.spC (.spC (.spT (.lf 72047123 72047123) (.lf 81043398 85173591)) (.spT (.lf 72260204 72260204) (.lf 81281062 85371644))) (.spC (.spT (.lf 72479832 72479832) (.lf 81639112 85610240)) (.spT (.lf 72705925 72705925) (.lf 81918561 85849768)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B2a_sub_127_p0 c4_B2a_sub_127_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B2a_sub_127_p2 c4_B2a_sub_127_p3))

private theorem c4_B2a_sub_128_p0 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 114488802 114488802) (.lf 120301621 128557645)) (.lf 120773392 128911473)) (.lf 170324213 170324213)) (.spT (.spC (.lf 121601418 129519740) (.lf 121601418 129519740)) (.lf 171474667 171474667))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_128_p1 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 121991497 130108472) (.lf 121991497 130108472)) (.lf 172687747 172687747)) (.spT (.spC (.lf 123068949 130893528) (.lf 123068949 130893528)) (.lf 173961305 173961305))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_128_p2 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 124117142 131342469) (.lf 124603875 131707519)) (.lf 175293564 175293564)) (.spT (.spC (.lf 125128851 132506492) (.lf 125128851 132506492)) (.lf 176683078 176683078))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_128_p3 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 126293458 133298832) (.lf 126293458 133298832)) (.lf 178128694 178128694)) (.spT (.spC (.lf 127344968 133848396) (.lf 127594176 134222207)) (.lf 179629520 179629520))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_128 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 114488802 114488802) (.lf 120301621 128557645)) (.lf 120773392 128911473)) (.lf 170324213 170324213)) (.spT (.spC (.lf 121601418 129519740) (.lf 121601418 129519740)) (.lf 171474667 171474667))) (.spC (.spT (.spC (.lf 121991497 130108472) (.lf 121991497 130108472)) (.lf 172687747 172687747)) (.spT (.spC (.lf 123068949 130893528) (.lf 123068949 130893528)) (.lf 173961305 173961305)))) (.spC (.spC (.spT (.spC (.lf 124117142 131342469) (.lf 124603875 131707519)) (.lf 175293564 175293564)) (.spT (.spC (.lf 125128851 132506492) (.lf 125128851 132506492)) (.lf 176683078 176683078))) (.spC (.spT (.spC (.lf 126293458 133298832) (.lf 126293458 133298832)) (.lf 178128694 178128694)) (.spT (.spC (.lf 127344968 133848396) (.lf 127594176 134222207)) (.lf 179629520 179629520))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B2a_sub_128_p0 c4_B2a_sub_128_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B2a_sub_128_p2 c4_B2a_sub_128_p3))

private theorem c4_B2a_sub_129_p0 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 214866594 214866594) (.lf 225996180 243218506)) (.spT (.lf 216410070 216410070) (.lf 227990264 244769460))) (.lf 327471537 327471537)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_129_p1 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 218029820 218029820) (.lf 230000049 246131836)) (.spT (.lf 219723402 219723402) (.lf 232254951 247935757))) (.lf 332743596 332743596)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_129_p2 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 221488818 221488818) (.lf 234077536 249506751)) (.spT (.lf 223324460 223324460) (.lf 236376922 251231291))) (.lf 338439706 338439706)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_129_p3 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 225229073 225229073) (.lf 238694450 253192808)) (.spT (.lf 227201718 227201718) (.lf 241039189 255068599))) (.lf 344543658 344543658)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_129 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 214866594 214866594) (.lf 225996180 243218506)) (.spT (.lf 216410070 216410070) (.lf 227990264 244769460))) (.lf 327471537 327471537)) (.spT (.spC (.spT (.lf 218029820 218029820) (.lf 230000049 246131836)) (.spT (.lf 219723402 219723402) (.lf 232254951 247935757))) (.lf 332743596 332743596))) (.spC (.spT (.spC (.spT (.lf 221488818 221488818) (.lf 234077536 249506751)) (.spT (.lf 223324460 223324460) (.lf 236376922 251231291))) (.lf 338439706 338439706)) (.spT (.spC (.spT (.lf 225229073 225229073) (.lf 238694450 253192808)) (.spT (.lf 227201718 227201718) (.lf 241039189 255068599))) (.lf 344543658 344543658)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B2a_sub_129_p0 c4_B2a_sub_129_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B2a_sub_129_p2 c4_B2a_sub_129_p3))

private theorem c4_B2a_sub_130_p0 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 393983031 428565444) (.lf 434739896 474416918)) (.spT (.lf 401769257 433673477) (.lf 443331594 480431106))) (.spC (.lf 602818957 663497906) (.lf 602818957 663497906))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_130_p1 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 409679566 439885752) (.lf 452060211 487563977)) (.spT (.lf 418180822 446490278) (.lf 461440907 495157874))) (.lf 626835649 681729496)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_130 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 393983031 428565444) (.lf 434739896 474416918)) (.spT (.lf 401769257 433673477) (.lf 443331594 480431106))) (.spC (.lf 602818957 663497906) (.lf 602818957 663497906))) (.spT (.spC (.spT (.lf 409679566 439885752) (.lf 452060211 487563977)) (.spT (.lf 418180822 446490278) (.lf 461440907 495157874))) (.lf 626835649 681729496))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B2a_sub_130_p0 c4_B2a_sub_130_p1)

theorem c4_B2a_sub_131 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 761545928 848452107) (.lf 838519387 940165165)) (.spT (.lf 793344155 871282107) (.lf 875414240 965320746))) (.spC (.lf 1140602759 1306261956) (.lf 1163323929 1319894658))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_132 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1451095837 1683413770) (.lf 1451095837 1683413770)) (.lf 1723951465 2030684568)) (.spT (.lf 1966911655 2364990365) (.spC (.lf 2194488210 2681971996) (.lf 2236431250 2698749212)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2a_sub_134_p0 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17519459 17519459) (.lf 23489146 23489146)) (.spT (.lf 17496019 17496019) (.lf 23457718 23457718))) (.spC (.lf 31494242 32835871) (.spT (.lf 29419418 29419418) (.lf 31448108 32835871)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_134_p1 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17472773 17472773) (.lf 23426552 23426552)) (.spT (.lf 17449721 17449721) (.lf 23395645 23395645))) (.spC (.spT (.lf 29380330 29380330) (.lf 31402094 32795021)) (.spT (.lf 29341568 29341568) (.lf 31371398 32748977)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_134_p2 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17426861 17426861) (.lf 23364995 23364995)) (.spT (.lf 17404191 17404191) (.lf 23334600 23334600))) (.spC (.spT (.lf 29303129 29303129) (.lf 31340739 32692677)) (.spT (.lf 29265010 29265010) (.lf 31294807 32646746)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_134_p3 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17381710 17381710) (.lf 23304459 23304459)) (.spT (.lf 17359417 17359417) (.lf 23274570 23274570))) (.spC (.spT (.lf 29227208 29227208) (.lf 31264335 32603173)) (.spT (.lf 29189723 29189723) (.lf 31233789 32557354)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_134_p4 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17337310 17337310) (.lf 23244930 23244930)) (.spT (.lf 17315388 17315388) (.lf 23215539 23215539))) (.spC (.spT (.lf 29152550 29152550) (.lf 31188332 32514024)) (.spT (.lf 29115689 29115689) (.lf 31157860 32468316)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_134_p5 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17293650 17293650) (.lf 23186393 23186393)) (.spT (.lf 17272094 17272094) (.lf 23157492 23157492))) (.spC (.spT (.lf 29079136 29079136) (.lf 31112300 32425082)) (.spT (.lf 29042890 29042890) (.lf 31081887 32379463)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_134_p6 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17250719 17250719) (.lf 23128833 23128833)) (.spT (.lf 17229523 17229523) (.lf 23100416 23100416))) (.spC (.spT (.lf 29006948 29006948) (.lf 31036305 32336002)) (.spT (.lf 28971308 28971308) (.lf 31005967 32290494)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_134_p7 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17208506 17208506) (.lf 23072237 23072237)) (.spT (.lf 17187666 17187666) (.lf 23044296 23044296))) (.spC (.spT (.lf 28935968 28935968) (.lf 30975747 32250229)) (.spT (.lf 28900925 28900925) (.lf 30945467 32204810)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_134 :
    evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17519459 17519459) (.lf 23489146 23489146)) (.spT (.lf 17496019 17496019) (.lf 23457718 23457718))) (.spC (.lf 31494242 32835871) (.spT (.lf 29419418 29419418) (.lf 31448108 32835871)))) (.spT (.spC (.spT (.lf 17472773 17472773) (.lf 23426552 23426552)) (.spT (.lf 17449721 17449721) (.lf 23395645 23395645))) (.spC (.spT (.lf 29380330 29380330) (.lf 31402094 32795021)) (.spT (.lf 29341568 29341568) (.lf 31371398 32748977))))) (.spC (.spT (.spC (.spT (.lf 17426861 17426861) (.lf 23364995 23364995)) (.spT (.lf 17404191 17404191) (.lf 23334600 23334600))) (.spC (.spT (.lf 29303129 29303129) (.lf 31340739 32692677)) (.spT (.lf 29265010 29265010) (.lf 31294807 32646746)))) (.spT (.spC (.spT (.lf 17381710 17381710) (.lf 23304459 23304459)) (.spT (.lf 17359417 17359417) (.lf 23274570 23274570))) (.spC (.spT (.lf 29227208 29227208) (.lf 31264335 32603173)) (.spT (.lf 29189723 29189723) (.lf 31233789 32557354)))))) (.spC (.spC (.spT (.spC (.spT (.lf 17337310 17337310) (.lf 23244930 23244930)) (.spT (.lf 17315388 17315388) (.lf 23215539 23215539))) (.spC (.spT (.lf 29152550 29152550) (.lf 31188332 32514024)) (.spT (.lf 29115689 29115689) (.lf 31157860 32468316)))) (.spT (.spC (.spT (.lf 17293650 17293650) (.lf 23186393 23186393)) (.spT (.lf 17272094 17272094) (.lf 23157492 23157492))) (.spC (.spT (.lf 29079136 29079136) (.lf 31112300 32425082)) (.spT (.lf 29042890 29042890) (.lf 31081887 32379463))))) (.spC (.spT (.spC (.spT (.lf 17250719 17250719) (.lf 23128833 23128833)) (.spT (.lf 17229523 17229523) (.lf 23100416 23100416))) (.spC (.spT (.lf 29006948 29006948) (.lf 31036305 32336002)) (.spT (.lf 28971308 28971308) (.lf 31005967 32290494)))) (.spT (.spC (.spT (.lf 17208506 17208506) (.lf 23072237 23072237)) (.spT (.lf 17187666 17187666) (.lf 23044296 23044296))) (.spC (.spT (.lf 28935968 28935968) (.lf 30975747 32250229)) (.spT (.lf 28900925 28900925) (.lf 30945467 32204810))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) c4_B2a_sub_134_p0 c4_B2a_sub_134_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) c4_B2a_sub_134_p2 c4_B2a_sub_134_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) c4_B2a_sub_134_p4 c4_B2a_sub_134_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) c4_B2a_sub_134_p6 c4_B2a_sub_134_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42263503 42263503) (.lf 45992952 48894848)) (.spT (.lf 42264021 42264021) (.lf 46015421 48872379))) (.spC (.spT (.lf 42266105 42266105) (.lf 46037889 48872357)) (.spT (.lf 42269731 42269731) (.lf 46082870 48894848)))) (.spC (.spC (.spT (.lf 42274875 42274875) (.lf 46105339 48894848)) (.spT (.lf 42281512 42281512) (.lf 46127851 48894848))) (.spC (.spT (.lf 42289622 42289622) (.lf 46172942 48917382)) (.spT (.lf 42299181 42299181) (.lf 46195487 48917382))))) (.spC (.spC (.spC (.spT (.lf 42310169 42310169) (.lf 46240623 48917393)) (.spT (.lf 42322566 42322566) (.lf 46263212 48939983))) (.spC (.spT (.lf 42336352 42336352) (.lf 46308391 48962583)) (.spT (.lf 42351508 42351508) (.lf 46353636 48962583)))) (.spC (.spC (.spT (.lf 42368016 42368016) (.lf 46398892 48985206)) (.spT (.lf 42385858 42385858) (.lf 46421548 49007862))) (.spC (.spT (.lf 42405017 42405017) (.lf 46466904 49030562)) (.spT (.lf 42425476 42425476) (.lf 46512304 49053262)))))) (.spC (.spC (.spC (.spC (.spT (.lf 42447220 42447220) (.lf 46556696 49075125)) (.spT (.lf 42470233 42470233) (.lf 46624927 49097868))) (.spC (.spT (.lf 42494500 42494500) (.lf 46670471 49120623)) (.spT (.lf 42520006 42520006) (.lf 46716069 49143423)))) (.spC (.spC (.spT (.lf 42546739 42546739) (.lf 46761613 49166144)) (.spT (.lf 42574684 42574684) (.lf 46807323 49211855))) (.spC (.spT (.lf 42603828 42603828) (.lf 46875933 49234732)) (.spT (.lf 42634159 42634159) (.lf 46921733 49257632))))) (.spC (.spC (.spC (.spT (.lf 42665666 42665666) (.lf 46990246 49303266)) (.spT (.lf 42698335 42698335) (.lf 47036157 49326222))) (.spC (.spT (.lf 42732157 42732157) (.lf 47105137 49372178)) (.spT (.lf 42767119 42767119) (.lf 47151160 49418202)))) (.spC (.spC (.spT (.lf 42803213 42803213) (.lf 47220376 49441259)) (.spT (.lf 42840427 42840427) (.lf 47289614 49487417))) (.spC (.spT (.lf 42878752 42878752) (.lf 47335818 49533621)) (.spT (.lf 42918179 42918179) (.lf 47405191 49579870))))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 70042502 70042502) (.lf 77940843 83000917)) (.spT (.lf 70167313 70167313) (.lf 78131314 83153294))) (.spC (.spT (.lf 70300417 70300417) (.lf 78360551 83268025)) (.spT (.lf 70441599 70441599) (.lf 78590460 83421297)))) (.spC (.spC (.spT (.lf 70590658 70590658) (.lf 78859595 83575026)) (.spT (.lf 70747408 70747408) (.lf 79090855 83767742))) (.spC (.spT (.lf 70911680 70911680) (.lf 79361451 83922255)) (.spT (.lf 71083312 71083312) (.lf 79555489 84116293))))) (.spC (.spC (.spC (.spT (.lf 71262158 71262158) (.lf 79865595 84309909)) (.spT (.lf 71448083 71448083) (.lf 80100034 84505275))) (.spC (.spT (.lf 71640960 71640960) (.lf 80413156 84700985)) (.spT (.lf 71840676 71840676) (.lf 80688543 84937032)))) (.spC (.spC (.spT (.lf 72047123 72047123) (.lf 81043398 85173591)) (.spT (.lf 72260204 72260204) (.lf 81281062 85371644))) (.spC (.spT (.lf 72479832 72479832) (.lf 81639112 85610240)) (.spT (.lf 72705925 72705925) (.lf 81918561 85849768)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 114488802 114488802) (.lf 120301621 128557645)) (.lf 120773392 128911473)) (.lf 170324213 170324213)) (.spT (.spC (.lf 121601418 129519740) (.lf 121601418 129519740)) (.lf 171474667 171474667))) (.spC (.spT (.spC (.lf 121991497 130108472) (.lf 121991497 130108472)) (.lf 172687747 172687747)) (.spT (.spC (.lf 123068949 130893528) (.lf 123068949 130893528)) (.lf 173961305 173961305)))) (.spC (.spC (.spT (.spC (.lf 124117142 131342469) (.lf 124603875 131707519)) (.lf 175293564 175293564)) (.spT (.spC (.lf 125128851 132506492) (.lf 125128851 132506492)) (.lf 176683078 176683078))) (.spC (.spT (.spC (.lf 126293458 133298832) (.lf 126293458 133298832)) (.lf 178128694 178128694)) (.spT (.spC (.lf 127344968 133848396) (.lf 127594176 134222207)) (.lf 179629520 179629520))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 214866594 214866594) (.lf 225996180 243218506)) (.spT (.lf 216410070 216410070) (.lf 227990264 244769460))) (.lf 327471537 327471537)) (.spT (.spC (.spT (.lf 218029820 218029820) (.lf 230000049 246131836)) (.spT (.lf 219723402 219723402) (.lf 232254951 247935757))) (.lf 332743596 332743596))) (.spC (.spT (.spC (.spT (.lf 221488818 221488818) (.lf 234077536 249506751)) (.spT (.lf 223324460 223324460) (.lf 236376922 251231291))) (.lf 338439706 338439706)) (.spT (.spC (.spT (.lf 225229073 225229073) (.lf 238694450 253192808)) (.spT (.lf 227201718 227201718) (.lf 241039189 255068599))) (.lf 344543658 344543658)))) = true) ∧
    (evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 393983031 428565444) (.lf 434739896 474416918)) (.spT (.lf 401769257 433673477) (.lf 443331594 480431106))) (.spC (.lf 602818957 663497906) (.lf 602818957 663497906))) (.spT (.spC (.spT (.lf 409679566 439885752) (.lf 452060211 487563977)) (.spT (.lf 418180822 446490278) (.lf 461440907 495157874))) (.lf 626835649 681729496))) = true) ∧
    (evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 761545928 848452107) (.lf 838519387 940165165)) (.spT (.lf 793344155 871282107) (.lf 875414240 965320746))) (.spC (.lf 1140602759 1306261956) (.lf 1163323929 1319894658))) = true) ∧
    (evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1451095837 1683413770) (.lf 1451095837 1683413770)) (.lf 1723951465 2030684568)) (.spT (.lf 1966911655 2364990365) (.spC (.lf 2194488210 2681971996) (.lf 2236431250 2698749212)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B2a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17519459 17519459) (.lf 23489146 23489146)) (.spT (.lf 17496019 17496019) (.lf 23457718 23457718))) (.spC (.lf 31494242 32835871) (.spT (.lf 29419418 29419418) (.lf 31448108 32835871)))) (.spT (.spC (.spT (.lf 17472773 17472773) (.lf 23426552 23426552)) (.spT (.lf 17449721 17449721) (.lf 23395645 23395645))) (.spC (.spT (.lf 29380330 29380330) (.lf 31402094 32795021)) (.spT (.lf 29341568 29341568) (.lf 31371398 32748977))))) (.spC (.spT (.spC (.spT (.lf 17426861 17426861) (.lf 23364995 23364995)) (.spT (.lf 17404191 17404191) (.lf 23334600 23334600))) (.spC (.spT (.lf 29303129 29303129) (.lf 31340739 32692677)) (.spT (.lf 29265010 29265010) (.lf 31294807 32646746)))) (.spT (.spC (.spT (.lf 17381710 17381710) (.lf 23304459 23304459)) (.spT (.lf 17359417 17359417) (.lf 23274570 23274570))) (.spC (.spT (.lf 29227208 29227208) (.lf 31264335 32603173)) (.spT (.lf 29189723 29189723) (.lf 31233789 32557354)))))) (.spC (.spC (.spT (.spC (.spT (.lf 17337310 17337310) (.lf 23244930 23244930)) (.spT (.lf 17315388 17315388) (.lf 23215539 23215539))) (.spC (.spT (.lf 29152550 29152550) (.lf 31188332 32514024)) (.spT (.lf 29115689 29115689) (.lf 31157860 32468316)))) (.spT (.spC (.spT (.lf 17293650 17293650) (.lf 23186393 23186393)) (.spT (.lf 17272094 17272094) (.lf 23157492 23157492))) (.spC (.spT (.lf 29079136 29079136) (.lf 31112300 32425082)) (.spT (.lf 29042890 29042890) (.lf 31081887 32379463))))) (.spC (.spT (.spC (.spT (.lf 17250719 17250719) (.lf 23128833 23128833)) (.spT (.lf 17229523 17229523) (.lf 23100416 23100416))) (.spC (.spT (.lf 29006948 29006948) (.lf 31036305 32336002)) (.spT (.lf 28971308 28971308) (.lf 31005967 32290494)))) (.spT (.spC (.spT (.lf 17208506 17208506) (.lf 23072237 23072237)) (.spT (.lf 17187666 17187666) (.lf 23044296 23044296))) (.spC (.spT (.lf 28935968 28935968) (.lf 30975747 32250229)) (.spT (.lf 28900925 28900925) (.lf 30945467 32204810))))))) = true) :=
  ⟨c4_B2a_sub_126, c4_B2a_sub_127, c4_B2a_sub_128, c4_B2a_sub_129, c4_B2a_sub_130, c4_B2a_sub_131, c4_B2a_sub_132, c4_B2a_bot_s2_0, c4_B2a_sub_134⟩
