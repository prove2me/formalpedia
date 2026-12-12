-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P12_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:34:42.187488+00:00
-- url     : https://prove2.me/submissions/474fbfcb-9779-4d19-b01d-3b550aeb98a5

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_188_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 37808249 37808249) (.lf 40319202 40607004)) (.lf 40338898 40587308)) (.lf 51090335 51090335)) (.spT (.lf 40463934 40463934) (.lf 51113723 51113723))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 40465929 40465929) (.lf 51138821 51138821)) (.spT (.lf 40469401 40469401) (.lf 51165603 51165603))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p2 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40474325 40474325) (.lf 51194046 51194046)) (.spT (.lf 40480680 40480680) (.lf 51224126 51224126))) (.spC (.spT (.lf 40488444 40488444) (.lf 51255819 51255819)) (.spT (.lf 40497597 40497597) (.lf 51289104 51289104)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p3 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40508117 40508117) (.lf 51323959 51323959)) (.spT (.lf 40519986 40519986) (.lf 51360365 51360365))) (.spC (.spT (.lf 40533185 40533185) (.lf 51398300 51398300)) (.spT (.lf 40547695 40547695) (.lf 51437746 51437746)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p4 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40563500 40563500) (.lf 51478685 51478685)) (.spT (.lf 40580582 40580582) (.lf 51521098 51521098))) (.spC (.spT (.lf 40598925 40598925) (.lf 51564969 51564969)) (.spT (.lf 40618513 40618513) (.lf 51610281 51610281)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p5 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 40639330 40639330) (.lf 51657018 51657018)) (.spT (.lf 40661363 40661363) (.lf 51705165 51705165))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p6 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 40684596 40684596) (.lf 51754707 51754707)) (.spT (.spC (.lf 40613672 40816444) (.lf 40613672 40816444)) (.lf 51805630 51805630))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p7 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 40653353 40833513) (.lf 40653353 40833513)) (.lf 51857919 51857919)) (.spT (.lf 40602844 40873145) (.lf 51911563 51911563))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p8 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 40642515 40912815) (.lf 40642515 40912815)) (.lf 51966547 51966547)) (.spT (.spC (.lf 40682224 40907322) (.lf 40682224 40907322)) (.lf 52022860 52022860))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p9 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 40721644 40946798) (.lf 40721644 40946798)) (.lf 52080490 52080490)) (.spT (.spC (.spT (.lf 38058641 38058641) (.lf 40761431 40986540)) (.lf 40761431 40986540)) (.lf 52139426 52139426))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p10 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 38083797 38083797) (.lf 40781324 41006367)) (.spT (.lf 38096768 38096768) (.lf 40801247 41026290))) (.lf 52199656 52199656)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p11 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 38110000 38110000) (.lf 40821150 41046148)) (.spT (.lf 38123491 38123491) (.lf 40841092 41066090))) (.lf 52261171 52261171)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p12 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 38137240 38137240) (.lf 40861180 41086090)) (.spT (.lf 38151246 38151246) (.lf 40881141 41086090))) (.lf 52323960 52323960)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p13 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 38165508 38165508) (.lf 40901103 41105988)) (.spT (.lf 38180024 38180024) (.lf 40921084 41125969))) (.lf 52388013 52388013)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p14 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 38194794 38194794) (.lf 40935541 41137573)) (.spT (.lf 38209816 38209816) (.lf 40955529 41157561))) (.lf 52453322 52453322)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_188_p15 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 38225089 38225089) (.lf 40975517 41177505)) (.spT (.lf 38240612 38240612) (.lf 40995525 41197512))) (.lf 52519877 52519877)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_188 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 37808249 37808249) (.lf 40319202 40607004)) (.lf 40338898 40587308)) (.lf 51090335 51090335)) (.spT (.lf 40463934 40463934) (.lf 51113723 51113723))) (.spC (.spT (.lf 40465929 40465929) (.lf 51138821 51138821)) (.spT (.lf 40469401 40469401) (.lf 51165603 51165603)))) (.spC (.spC (.spT (.lf 40474325 40474325) (.lf 51194046 51194046)) (.spT (.lf 40480680 40480680) (.lf 51224126 51224126))) (.spC (.spT (.lf 40488444 40488444) (.lf 51255819 51255819)) (.spT (.lf 40497597 40497597) (.lf 51289104 51289104))))) (.spC (.spC (.spC (.spT (.lf 40508117 40508117) (.lf 51323959 51323959)) (.spT (.lf 40519986 40519986) (.lf 51360365 51360365))) (.spC (.spT (.lf 40533185 40533185) (.lf 51398300 51398300)) (.spT (.lf 40547695 40547695) (.lf 51437746 51437746)))) (.spC (.spC (.spT (.lf 40563500 40563500) (.lf 51478685 51478685)) (.spT (.lf 40580582 40580582) (.lf 51521098 51521098))) (.spC (.spT (.lf 40598925 40598925) (.lf 51564969 51564969)) (.spT (.lf 40618513 40618513) (.lf 51610281 51610281)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40639330 40639330) (.lf 51657018 51657018)) (.spT (.lf 40661363 40661363) (.lf 51705165 51705165))) (.spC (.spT (.lf 40684596 40684596) (.lf 51754707 51754707)) (.spT (.spC (.lf 40613672 40816444) (.lf 40613672 40816444)) (.lf 51805630 51805630)))) (.spC (.spC (.spT (.spC (.lf 40653353 40833513) (.lf 40653353 40833513)) (.lf 51857919 51857919)) (.spT (.lf 40602844 40873145) (.lf 51911563 51911563))) (.spC (.spT (.spC (.lf 40642515 40912815) (.lf 40642515 40912815)) (.lf 51966547 51966547)) (.spT (.spC (.lf 40682224 40907322) (.lf 40682224 40907322)) (.lf 52022860 52022860))))) (.spC (.spC (.spC (.spT (.spC (.lf 40721644 40946798) (.lf 40721644 40946798)) (.lf 52080490 52080490)) (.spT (.spC (.spT (.lf 38058641 38058641) (.lf 40761431 40986540)) (.lf 40761431 40986540)) (.lf 52139426 52139426))) (.spC (.spT (.spC (.spT (.lf 38083797 38083797) (.lf 40781324 41006367)) (.spT (.lf 38096768 38096768) (.lf 40801247 41026290))) (.lf 52199656 52199656)) (.spT (.spC (.spT (.lf 38110000 38110000) (.lf 40821150 41046148)) (.spT (.lf 38123491 38123491) (.lf 40841092 41066090))) (.lf 52261171 52261171)))) (.spC (.spC (.spT (.spC (.spT (.lf 38137240 38137240) (.lf 40861180 41086090)) (.spT (.lf 38151246 38151246) (.lf 40881141 41086090))) (.lf 52323960 52323960)) (.spT (.spC (.spT (.lf 38165508 38165508) (.lf 40901103 41105988)) (.spT (.lf 38180024 38180024) (.lf 40921084 41125969))) (.lf 52388013 52388013))) (.spC (.spT (.spC (.spT (.lf 38194794 38194794) (.lf 40935541 41137573)) (.spT (.lf 38209816 38209816) (.lf 40955529 41157561))) (.lf 52453322 52453322)) (.spT (.spC (.spT (.lf 38225089 38225089) (.lf 40975517 41177505)) (.spT (.lf 38240612 38240612) (.lf 40995525 41197512))) (.lf 52519877 52519877))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) c4_B0a_sub_188_p0 c4_B0a_sub_188_p1) c4_B0a_sub_188_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B0a_sub_188_p3 c4_B0a_sub_188_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) c4_B0a_sub_188_p5 c4_B0a_sub_188_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) c4_B0a_sub_188_p7 c4_B0a_sub_188_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) c4_B0a_sub_188_p9 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) c4_B0a_sub_188_p10 c4_B0a_sub_188_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) c4_B0a_sub_188_p12 c4_B0a_sub_188_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) c4_B0a_sub_188_p14 c4_B0a_sub_188_p15)))))

private theorem c4_B0a_sub_189_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61717232 61717232) (.lf 66735851 67324975)) (.spT (.lf 61763512 61763512) (.lf 66768437 67357560))) (.lf 88335922 88335922)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61811712 61811712) (.lf 66833672 67422437)) (.spT (.lf 61861805 61861805) (.lf 66898971 67487736))) (.lf 88547825 88547825)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p2 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61913767 61913767) (.lf 66976125 67542291)) (.spT (.lf 61967571 61967571) (.lf 67041467 67607633))) (.lf 88769334 88769334)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p3 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62023194 62023194) (.lf 67127998 67710796)) (.spT (.lf 62080611 62080611) (.lf 67193617 67743605))) (.lf 89000218 89000218)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p4 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62139802 62139802) (.lf 67270521 67814552)) (.spT (.lf 62200743 62200743) (.lf 67336183 67880214))) (.lf 89240268 89240268)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p5 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62263415 62263415) (.lf 67402085 67961677)) (.spT (.lf 62327797 62327797) (.lf 67500819 68027499))) (.lf 89489288 89489288)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p6 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62393869 62393869) (.lf 67566674 68115348)) (.spT (.lf 62461614 62461614) (.lf 67632689 68181363))) (.lf 89747098 89747098)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p7 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62531013 62531013) (.lf 67731793 68274815)) (.spT (.lf 62602050 62602050) (.lf 67831058 68340992))) (.lf 90013533 90013533)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p8 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62674706 62674706) (.lf 67896170 68433189)) (.spT (.lf 62748968 62748968) (.lf 67995725 68532744))) (.lf 90288440 90288440)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p9 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62824818 62824818) (.lf 68095377 68598759)) (.spT (.lf 62902243 62902243) (.lf 68195223 68698605))) (.lf 90571680 90571680)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p10 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62981228 62981228) (.lf 68284453 68792682)) (.spT (.lf 63061760 63061760) (.lf 68384528 68892757))) (.lf 90863125 90863125)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p11 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63143826 63143826) (.lf 68484701 68981744)) (.spT (.lf 63227412 63227412) (.lf 68585069 69082112))) (.lf 91162658 91162658)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p12 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63312508 63312508) (.lf 68675204 69171294)) (.spT (.lf 63399101 63399101) (.lf 68742270 69271893))) (.lf 91470175 91470175)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p13 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63487181 63487181) (.lf 68876696 69372427)) (.spT (.lf 63576737 63576737) (.lf 68977590 69473321))) (.lf 91785579 91785579)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p14 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63667758 63667758) (.lf 69078485 69574063)) (.spT (.lf 63760236 63760236) (.lf 69179723 69641555))) (.lf 92108783 92108783)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_189_p15 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63854161 63854161) (.lf 69315055 69776349)) (.spT (.lf 63949524 63949524) (.lf 69416640 69877934))) (.lf 92439710 92439710)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_189 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 61717232 61717232) (.lf 66735851 67324975)) (.spT (.lf 61763512 61763512) (.lf 66768437 67357560))) (.lf 88335922 88335922)) (.spT (.spC (.spT (.lf 61811712 61811712) (.lf 66833672 67422437)) (.spT (.lf 61861805 61861805) (.lf 66898971 67487736))) (.lf 88547825 88547825))) (.spC (.spT (.spC (.spT (.lf 61913767 61913767) (.lf 66976125 67542291)) (.spT (.lf 61967571 61967571) (.lf 67041467 67607633))) (.lf 88769334 88769334)) (.spT (.spC (.spT (.lf 62023194 62023194) (.lf 67127998 67710796)) (.spT (.lf 62080611 62080611) (.lf 67193617 67743605))) (.lf 89000218 89000218)))) (.spC (.spC (.spT (.spC (.spT (.lf 62139802 62139802) (.lf 67270521 67814552)) (.spT (.lf 62200743 62200743) (.lf 67336183 67880214))) (.lf 89240268 89240268)) (.spT (.spC (.spT (.lf 62263415 62263415) (.lf 67402085 67961677)) (.spT (.lf 62327797 62327797) (.lf 67500819 68027499))) (.lf 89489288 89489288))) (.spC (.spT (.spC (.spT (.lf 62393869 62393869) (.lf 67566674 68115348)) (.spT (.lf 62461614 62461614) (.lf 67632689 68181363))) (.lf 89747098 89747098)) (.spT (.spC (.spT (.lf 62531013 62531013) (.lf 67731793 68274815)) (.spT (.lf 62602050 62602050) (.lf 67831058 68340992))) (.lf 90013533 90013533))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62674706 62674706) (.lf 67896170 68433189)) (.spT (.lf 62748968 62748968) (.lf 67995725 68532744))) (.lf 90288440 90288440)) (.spT (.spC (.spT (.lf 62824818 62824818) (.lf 68095377 68598759)) (.spT (.lf 62902243 62902243) (.lf 68195223 68698605))) (.lf 90571680 90571680))) (.spC (.spT (.spC (.spT (.lf 62981228 62981228) (.lf 68284453 68792682)) (.spT (.lf 63061760 63061760) (.lf 68384528 68892757))) (.lf 90863125 90863125)) (.spT (.spC (.spT (.lf 63143826 63143826) (.lf 68484701 68981744)) (.spT (.lf 63227412 63227412) (.lf 68585069 69082112))) (.lf 91162658 91162658)))) (.spC (.spC (.spT (.spC (.spT (.lf 63312508 63312508) (.lf 68675204 69171294)) (.spT (.lf 63399101 63399101) (.lf 68742270 69271893))) (.lf 91470175 91470175)) (.spT (.spC (.spT (.lf 63487181 63487181) (.lf 68876696 69372427)) (.spT (.lf 63576737 63576737) (.lf 68977590 69473321))) (.lf 91785579 91785579))) (.spC (.spT (.spC (.spT (.lf 63667758 63667758) (.lf 69078485 69574063)) (.spT (.lf 63760236 63760236) (.lf 69179723 69641555))) (.lf 92108783 92108783)) (.spT (.spC (.spT (.lf 63854161 63854161) (.lf 69315055 69776349)) (.spT (.lf 63949524 63949524) (.lf 69416640 69877934))) (.lf 92439710 92439710)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) c4_B0a_sub_189_p0 c4_B0a_sub_189_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) c4_B0a_sub_189_p2 c4_B0a_sub_189_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) c4_B0a_sub_189_p4 c4_B0a_sub_189_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) c4_B0a_sub_189_p6 c4_B0a_sub_189_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) c4_B0a_sub_189_p8 c4_B0a_sub_189_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) c4_B0a_sub_189_p10 c4_B0a_sub_189_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) c4_B0a_sub_189_p12 c4_B0a_sub_189_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) c4_B0a_sub_189_p14 c4_B0a_sub_189_p15))))

private theorem c4_B0a_sub_190_p0 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109612555 109612555) (.lf 130889188 130889188)) (.spT (.lf 109916866 109916866) (.lf 119801631 121352900))) (.spC (.spT (.lf 152165821 152165821) (.lf 161409556 164021820)) (.lf 161567337 164100710))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_190_p1 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110232448 110232448) (.lf 120211109 121641886)) (.spT (.lf 110559050 110559050) (.lf 120564325 122053971))) (.spC (.lf 162595924 165132796) (.lf 162595924 165132796))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_190_p2 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110896439 110896439) (.lf 120916495 122392442)) (.spT (.lf 111244404 111244404) (.lf 121331608 122807555))) (.spC (.lf 163790653 166262218) (.lf 163790653 166262218))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_190_p3 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111602750 111602750) (.lf 121781585 123183884)) (.spT (.lf 111971297 111971297) (.lf 122257294 123659593))) (.spC (.lf 165275008 167680791) (.lf 165275008 167680791))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_190_p4 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112349881 112349881) (.lf 122674791 124055995)) (.spT (.lf 112738355 112738355) (.lf 123094090 124475294))) (.spC (.lf 166769878 168896102) (.lf 166769878 168896102))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_190_p5 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113136583 113136583) (.lf 123576577 124883212)) (.spT (.lf 113544441 113544441) (.lf 123999164 125366169))) (.spC (.lf 168077877 170135376) (.lf 168077877 170135376))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_190_p6 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113961821 113961821) (.lf 124483454 125848539)) (.spT (.lf 114388622 114388622) (.lf 124970193 126335278))) (.spC (.lf 169394083 171455070) (.lf 169394083 171455070))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_190_p7 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114824756 114824756) (.lf 125582916 126749501)) (.spT (.lf 115270148 115270148) (.lf 125951194 127240539))) (.spC (.lf 170890203 172881597) (.lf 170890203 172881597))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_190 :
    evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 109612555 109612555) (.lf 130889188 130889188)) (.spT (.lf 109916866 109916866) (.lf 119801631 121352900))) (.spC (.spT (.lf 152165821 152165821) (.lf 161409556 164021820)) (.lf 161567337 164100710))) (.spT (.spC (.spT (.lf 110232448 110232448) (.lf 120211109 121641886)) (.spT (.lf 110559050 110559050) (.lf 120564325 122053971))) (.spC (.lf 162595924 165132796) (.lf 162595924 165132796)))) (.spC (.spT (.spC (.spT (.lf 110896439 110896439) (.lf 120916495 122392442)) (.spT (.lf 111244404 111244404) (.lf 121331608 122807555))) (.spC (.lf 163790653 166262218) (.lf 163790653 166262218))) (.spT (.spC (.spT (.lf 111602750 111602750) (.lf 121781585 123183884)) (.spT (.lf 111971297 111971297) (.lf 122257294 123659593))) (.spC (.lf 165275008 167680791) (.lf 165275008 167680791))))) (.spC (.spC (.spT (.spC (.spT (.lf 112349881 112349881) (.lf 122674791 124055995)) (.spT (.lf 112738355 112738355) (.lf 123094090 124475294))) (.spC (.lf 166769878 168896102) (.lf 166769878 168896102))) (.spT (.spC (.spT (.lf 113136583 113136583) (.lf 123576577 124883212)) (.spT (.lf 113544441 113544441) (.lf 123999164 125366169))) (.spC (.lf 168077877 170135376) (.lf 168077877 170135376)))) (.spC (.spT (.spC (.spT (.lf 113961821 113961821) (.lf 124483454 125848539)) (.spT (.lf 114388622 114388622) (.lf 124970193 126335278))) (.spC (.lf 169394083 171455070) (.lf 169394083 171455070))) (.spT (.spC (.spT (.lf 114824756 114824756) (.lf 125582916 126749501)) (.spT (.lf 115270148 115270148) (.lf 125951194 127240539))) (.spC (.lf 170890203 172881597) (.lf 170890203 172881597)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B0a_sub_190_p0 c4_B0a_sub_190_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B0a_sub_190_p2 c4_B0a_sub_190_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B0a_sub_190_p4 c4_B0a_sub_190_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B0a_sub_190_p6 c4_B0a_sub_190_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 37808249 37808249) (.lf 40319202 40607004)) (.lf 40338898 40587308)) (.lf 51090335 51090335)) (.spT (.lf 40463934 40463934) (.lf 51113723 51113723))) (.spC (.spT (.lf 40465929 40465929) (.lf 51138821 51138821)) (.spT (.lf 40469401 40469401) (.lf 51165603 51165603)))) (.spC (.spC (.spT (.lf 40474325 40474325) (.lf 51194046 51194046)) (.spT (.lf 40480680 40480680) (.lf 51224126 51224126))) (.spC (.spT (.lf 40488444 40488444) (.lf 51255819 51255819)) (.spT (.lf 40497597 40497597) (.lf 51289104 51289104))))) (.spC (.spC (.spC (.spT (.lf 40508117 40508117) (.lf 51323959 51323959)) (.spT (.lf 40519986 40519986) (.lf 51360365 51360365))) (.spC (.spT (.lf 40533185 40533185) (.lf 51398300 51398300)) (.spT (.lf 40547695 40547695) (.lf 51437746 51437746)))) (.spC (.spC (.spT (.lf 40563500 40563500) (.lf 51478685 51478685)) (.spT (.lf 40580582 40580582) (.lf 51521098 51521098))) (.spC (.spT (.lf 40598925 40598925) (.lf 51564969 51564969)) (.spT (.lf 40618513 40618513) (.lf 51610281 51610281)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40639330 40639330) (.lf 51657018 51657018)) (.spT (.lf 40661363 40661363) (.lf 51705165 51705165))) (.spC (.spT (.lf 40684596 40684596) (.lf 51754707 51754707)) (.spT (.spC (.lf 40613672 40816444) (.lf 40613672 40816444)) (.lf 51805630 51805630)))) (.spC (.spC (.spT (.spC (.lf 40653353 40833513) (.lf 40653353 40833513)) (.lf 51857919 51857919)) (.spT (.lf 40602844 40873145) (.lf 51911563 51911563))) (.spC (.spT (.spC (.lf 40642515 40912815) (.lf 40642515 40912815)) (.lf 51966547 51966547)) (.spT (.spC (.lf 40682224 40907322) (.lf 40682224 40907322)) (.lf 52022860 52022860))))) (.spC (.spC (.spC (.spT (.spC (.lf 40721644 40946798) (.lf 40721644 40946798)) (.lf 52080490 52080490)) (.spT (.spC (.spT (.lf 38058641 38058641) (.lf 40761431 40986540)) (.lf 40761431 40986540)) (.lf 52139426 52139426))) (.spC (.spT (.spC (.spT (.lf 38083797 38083797) (.lf 40781324 41006367)) (.spT (.lf 38096768 38096768) (.lf 40801247 41026290))) (.lf 52199656 52199656)) (.spT (.spC (.spT (.lf 38110000 38110000) (.lf 40821150 41046148)) (.spT (.lf 38123491 38123491) (.lf 40841092 41066090))) (.lf 52261171 52261171)))) (.spC (.spC (.spT (.spC (.spT (.lf 38137240 38137240) (.lf 40861180 41086090)) (.spT (.lf 38151246 38151246) (.lf 40881141 41086090))) (.lf 52323960 52323960)) (.spT (.spC (.spT (.lf 38165508 38165508) (.lf 40901103 41105988)) (.spT (.lf 38180024 38180024) (.lf 40921084 41125969))) (.lf 52388013 52388013))) (.spC (.spT (.spC (.spT (.lf 38194794 38194794) (.lf 40935541 41137573)) (.spT (.lf 38209816 38209816) (.lf 40955529 41157561))) (.lf 52453322 52453322)) (.spT (.spC (.spT (.lf 38225089 38225089) (.lf 40975517 41177505)) (.spT (.lf 38240612 38240612) (.lf 40995525 41197512))) (.lf 52519877 52519877))))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 61717232 61717232) (.lf 66735851 67324975)) (.spT (.lf 61763512 61763512) (.lf 66768437 67357560))) (.lf 88335922 88335922)) (.spT (.spC (.spT (.lf 61811712 61811712) (.lf 66833672 67422437)) (.spT (.lf 61861805 61861805) (.lf 66898971 67487736))) (.lf 88547825 88547825))) (.spC (.spT (.spC (.spT (.lf 61913767 61913767) (.lf 66976125 67542291)) (.spT (.lf 61967571 61967571) (.lf 67041467 67607633))) (.lf 88769334 88769334)) (.spT (.spC (.spT (.lf 62023194 62023194) (.lf 67127998 67710796)) (.spT (.lf 62080611 62080611) (.lf 67193617 67743605))) (.lf 89000218 89000218)))) (.spC (.spC (.spT (.spC (.spT (.lf 62139802 62139802) (.lf 67270521 67814552)) (.spT (.lf 62200743 62200743) (.lf 67336183 67880214))) (.lf 89240268 89240268)) (.spT (.spC (.spT (.lf 62263415 62263415) (.lf 67402085 67961677)) (.spT (.lf 62327797 62327797) (.lf 67500819 68027499))) (.lf 89489288 89489288))) (.spC (.spT (.spC (.spT (.lf 62393869 62393869) (.lf 67566674 68115348)) (.spT (.lf 62461614 62461614) (.lf 67632689 68181363))) (.lf 89747098 89747098)) (.spT (.spC (.spT (.lf 62531013 62531013) (.lf 67731793 68274815)) (.spT (.lf 62602050 62602050) (.lf 67831058 68340992))) (.lf 90013533 90013533))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 62674706 62674706) (.lf 67896170 68433189)) (.spT (.lf 62748968 62748968) (.lf 67995725 68532744))) (.lf 90288440 90288440)) (.spT (.spC (.spT (.lf 62824818 62824818) (.lf 68095377 68598759)) (.spT (.lf 62902243 62902243) (.lf 68195223 68698605))) (.lf 90571680 90571680))) (.spC (.spT (.spC (.spT (.lf 62981228 62981228) (.lf 68284453 68792682)) (.spT (.lf 63061760 63061760) (.lf 68384528 68892757))) (.lf 90863125 90863125)) (.spT (.spC (.spT (.lf 63143826 63143826) (.lf 68484701 68981744)) (.spT (.lf 63227412 63227412) (.lf 68585069 69082112))) (.lf 91162658 91162658)))) (.spC (.spC (.spT (.spC (.spT (.lf 63312508 63312508) (.lf 68675204 69171294)) (.spT (.lf 63399101 63399101) (.lf 68742270 69271893))) (.lf 91470175 91470175)) (.spT (.spC (.spT (.lf 63487181 63487181) (.lf 68876696 69372427)) (.spT (.lf 63576737 63576737) (.lf 68977590 69473321))) (.lf 91785579 91785579))) (.spC (.spT (.spC (.spT (.lf 63667758 63667758) (.lf 69078485 69574063)) (.spT (.lf 63760236 63760236) (.lf 69179723 69641555))) (.lf 92108783 92108783)) (.spT (.spC (.spT (.lf 63854161 63854161) (.lf 69315055 69776349)) (.spT (.lf 63949524 63949524) (.lf 69416640 69877934))) (.lf 92439710 92439710)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 109612555 109612555) (.lf 130889188 130889188)) (.spT (.lf 109916866 109916866) (.lf 119801631 121352900))) (.spC (.spT (.lf 152165821 152165821) (.lf 161409556 164021820)) (.lf 161567337 164100710))) (.spT (.spC (.spT (.lf 110232448 110232448) (.lf 120211109 121641886)) (.spT (.lf 110559050 110559050) (.lf 120564325 122053971))) (.spC (.lf 162595924 165132796) (.lf 162595924 165132796)))) (.spC (.spT (.spC (.spT (.lf 110896439 110896439) (.lf 120916495 122392442)) (.spT (.lf 111244404 111244404) (.lf 121331608 122807555))) (.spC (.lf 163790653 166262218) (.lf 163790653 166262218))) (.spT (.spC (.spT (.lf 111602750 111602750) (.lf 121781585 123183884)) (.spT (.lf 111971297 111971297) (.lf 122257294 123659593))) (.spC (.lf 165275008 167680791) (.lf 165275008 167680791))))) (.spC (.spC (.spT (.spC (.spT (.lf 112349881 112349881) (.lf 122674791 124055995)) (.spT (.lf 112738355 112738355) (.lf 123094090 124475294))) (.spC (.lf 166769878 168896102) (.lf 166769878 168896102))) (.spT (.spC (.spT (.lf 113136583 113136583) (.lf 123576577 124883212)) (.spT (.lf 113544441 113544441) (.lf 123999164 125366169))) (.spC (.lf 168077877 170135376) (.lf 168077877 170135376)))) (.spC (.spT (.spC (.spT (.lf 113961821 113961821) (.lf 124483454 125848539)) (.spT (.lf 114388622 114388622) (.lf 124970193 126335278))) (.spC (.lf 169394083 171455070) (.lf 169394083 171455070))) (.spT (.spC (.spT (.lf 114824756 114824756) (.lf 125582916 126749501)) (.spT (.lf 115270148 115270148) (.lf 125951194 127240539))) (.spC (.lf 170890203 172881597) (.lf 170890203 172881597)))))) = true) :=
  ⟨c4_B0a_sub_188, c4_B0a_sub_189, c4_B0a_sub_190⟩
