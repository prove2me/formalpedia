-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P08_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:18:11.747083+00:00
-- url     : https://prove2.me/submissions/893c3a68-6a8c-4967-b928-9fc10ca13f21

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_152_p0 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111895009 111895009) (.lf 119980772 124751138)) (.spT (.lf 112205657 112205657) (.lf 120391263 125102988))) (.lf 166465446 166465446)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_152_p1 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112527811 112527811) (.lf 120803479 125445194)) (.spT (.lf 112861213 112861213) (.lf 121216987 125799629))) (.lf 167589836 167589836)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_152_p2 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113205628 113205628) (.lf 121631387 126097772)) (.spT (.lf 113560838 113560838) (.lf 122107439 126514318))) (.lf 168775433 168775433)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_152_p3 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113926646 113926646) (.lf 122525297 126871907)) (.spT (.lf 114302867 114302867) (.lf 122944904 127291514))) (.lf 170020138 170020138)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_152_p4 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114689335 114689335) (.lf 123501656 127712821)) (.spT (.lf 115085898 115085898) (.lf 123923781 128074642))) (.lf 171322214 171322214)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_152_p5 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 115492418 115492418) (.lf 124452097 128547409)) (.spT (.lf 115908769 115908769) (.lf 124939667 128913086))) (.lf 172680249 172680249)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_152_p6 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 116334839 116334839) (.lf 125488968 129432747)) (.spT (.lf 116770528 116770528) (.lf 125980600 129924378))) (.lf 174093113 174093113)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_152_p7 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 117215744 117215744) (.lf 126490910 130314044)) (.spT (.lf 117670410 117670410) (.lf 126985982 130809116))) (.lf 175559937 175559937)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_152 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 111895009 111895009) (.lf 119980772 124751138)) (.spT (.lf 112205657 112205657) (.lf 120391263 125102988))) (.lf 166465446 166465446)) (.spT (.spC (.spT (.lf 112527811 112527811) (.lf 120803479 125445194)) (.spT (.lf 112861213 112861213) (.lf 121216987 125799629))) (.lf 167589836 167589836))) (.spC (.spT (.spC (.spT (.lf 113205628 113205628) (.lf 121631387 126097772)) (.spT (.lf 113560838 113560838) (.lf 122107439 126514318))) (.lf 168775433 168775433)) (.spT (.spC (.spT (.lf 113926646 113926646) (.lf 122525297 126871907)) (.spT (.lf 114302867 114302867) (.lf 122944904 127291514))) (.lf 170020138 170020138)))) (.spC (.spC (.spT (.spC (.spT (.lf 114689335 114689335) (.lf 123501656 127712821)) (.spT (.lf 115085898 115085898) (.lf 123923781 128074642))) (.lf 171322214 171322214)) (.spT (.spC (.spT (.lf 115492418 115492418) (.lf 124452097 128547409)) (.spT (.lf 115908769 115908769) (.lf 124939667 128913086))) (.lf 172680249 172680249))) (.spC (.spT (.spC (.spT (.lf 116334839 116334839) (.lf 125488968 129432747)) (.spT (.lf 116770528 116770528) (.lf 125980600 129924378))) (.lf 174093113 174093113)) (.spT (.spC (.spT (.lf 117215744 117215744) (.lf 126490910 130314044)) (.spT (.lf 117670410 117670410) (.lf 126985982 130809116))) (.lf 175559937 175559937))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B1a_sub_152_p0 c4_B1a_sub_152_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B1a_sub_152_p2 c4_B1a_sub_152_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B1a_sub_152_p4 c4_B1a_sub_152_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B1a_sub_152_p6 c4_B1a_sub_152_p7)))

private theorem c4_B1a_sub_153_p0 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 209998700 209998700) (.lf 225175542 236000696)) (.spT (.lf 211507208 211507208) (.lf 227276885 237659652))) (.lf 310392597 325854635)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_153_p1 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 213090262 213090262) (.lf 228943243 239197463)) (.spT (.lf 214745476 214745476) (.lf 231079746 240996624))) (.lf 325205149 325205149)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_153_p2 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 216470895 216470895) (.lf 233221176 242809552)) (.spT (.lf 218264950 218264950) (.lf 235283053 244642332))) (.lf 330772211 330772211)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_153_p3 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 220126413 220126413) (.lf 237474503 246590471)) (.spT (.lf 222054367 222054367) (.lf 239691710 248457593))) (.lf 336737875 336737875)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_153 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 209998700 209998700) (.lf 225175542 236000696)) (.spT (.lf 211507208 211507208) (.lf 227276885 237659652))) (.lf 310392597 325854635)) (.spT (.spC (.spT (.lf 213090262 213090262) (.lf 228943243 239197463)) (.spT (.lf 214745476 214745476) (.lf 231079746 240996624))) (.lf 325205149 325205149))) (.spC (.spT (.spC (.spT (.lf 216470895 216470895) (.lf 233221176 242809552)) (.spT (.lf 218264950 218264950) (.lf 235283053 244642332))) (.lf 330772211 330772211)) (.spT (.spC (.spT (.lf 220126413 220126413) (.lf 237474503 246590471)) (.spT (.lf 222054367 222054367) (.lf 239691710 248457593))) (.lf 336737875 336737875)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B1a_sub_153_p0 c4_B1a_sub_153_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B1a_sub_153_p2 c4_B1a_sub_153_p3))

private theorem c4_B1a_sub_154_p0 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 393054212 415645811) (.lf 433714993 461389189)) (.spT (.lf 400822082 422462787) (.lf 442286435 468246343))) (.spC (.lf 596112083 641532340) (.lf 601397806 646818063))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_154_p1 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 407549304 428585547) (.lf 450680871 475238059)) (.spT (.lf 415571928 435429902) (.lf 459552542 483000770))) (.spC (.lf 625357878 664925726) (.lf 625357878 664925726))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_154 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 393054212 415645811) (.lf 433714993 461389189)) (.spT (.lf 400822082 422462787) (.lf 442286435 468246343))) (.spC (.lf 596112083 641532340) (.lf 601397806 646818063))) (.spT (.spC (.spT (.lf 407549304 428585547) (.lf 450680871 475238059)) (.spT (.lf 415571928 435429902) (.lf 459552542 483000770))) (.spC (.lf 625357878 664925726) (.lf 625357878 664925726)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B1a_sub_154_p0 c4_B1a_sub_154_p1)

theorem c4_B1a_sub_155 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 761727162 827302161) (.lf 917684231 1007884031)) (.spT (.lf 793528892 851940016) (.lf 954286900 1038350898))) (.spC (.spT (.lf 1069580201 1187606817) (.lf 1145659127 1277111436)) (.lf 1168481022 1295368952))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_156 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1429236779 1631791492) (.lf 1457707632 1648874003)) (.spC (.lf 1731806502 1997727112) (.lf 1731806502 1997727112))) (.spT (.spC (.lf 1980364342 2334715817) (.lf 1980364342 2334715817)) (.spC (.lf 2209497407 2649773780) (.lf 2251440447 2670745300)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B1a_sub_158_p0 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15669205 15669205) (.lf 16891063 17286139)) (.spT (.lf 15658683 15658683) (.lf 16882844 17277920))) (.lf 22956990 22956990)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_158_p1 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15648204 15648204) (.lf 16874588 17260132)) (.spT (.lf 15637768 15637768) (.lf 16858173 17251924))) (.lf 22926274 22926274)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_158_p2 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28791431 28791431) (.lf 31257334 32011308)) (.spT (.lf 28752908 28752908) (.lf 31211524 31965498))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_158_p3 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15627376 15627376) (.lf 16849853 17234455)) (.spT (.lf 15617028 15617028) (.lf 16833462 17226260))) (.lf 22895813 22895813)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_158_p4 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15606723 15606723) (.lf 16833430 17209917)) (.spT (.lf 15596460 15596460) (.lf 16817056 17209917))) (.lf 22865606 22865606)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_158_p5 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28714707 28714707) (.lf 31181096 31922279)) (.spT (.lf 28676823 28676823) (.lf 31135399 31876581))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_158_p6 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15586241 15586241) (.lf 16808816 17193180)) (.spT (.lf 15576064 15576064) (.lf 16792465 17176829))) (.lf 22835651 22835651)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_158_p7 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15565929 15565929) (.lf 16792433 17168693)) (.spT (.lf 15555837 15555837) (.lf 16776098 17160526))) (.lf 22805945 22805945)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_158_p8 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28639254 28639254) (.lf 31105156 31836379)) (.spT (.lf 28601998 28601998) (.lf 31059570 31790792))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_158_p9 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15545787 15545787) (.lf 16767819 17136328)) (.spT (.lf 15535780 15535780) (.lf 16751508 17136328))) (.lf 22776487 22776487)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_158_p10 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15525814 15525814) (.lf 16751476 17125390)) (.spT (.lf 15515889 15515889) (.lf 16735181 17109095))) (.lf 22747275 22747275)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_158_p11 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28565054 28565054) (.lf 31014131 31744964)) (.spT (.lf 28528417 28528417) (.lf 30983814 31699489))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_158 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15669205 15669205) (.lf 16891063 17286139)) (.spT (.lf 15658683 15658683) (.lf 16882844 17277920))) (.lf 22956990 22956990)) (.spT (.spC (.spT (.lf 15648204 15648204) (.lf 16874588 17260132)) (.spT (.lf 15637768 15637768) (.lf 16858173 17251924))) (.lf 22926274 22926274))) (.spC (.spT (.lf 28791431 28791431) (.lf 31257334 32011308)) (.spT (.lf 28752908 28752908) (.lf 31211524 31965498)))) (.spT (.spC (.spT (.spC (.spT (.lf 15627376 15627376) (.lf 16849853 17234455)) (.spT (.lf 15617028 15617028) (.lf 16833462 17226260))) (.lf 22895813 22895813)) (.spT (.spC (.spT (.lf 15606723 15606723) (.lf 16833430 17209917)) (.spT (.lf 15596460 15596460) (.lf 16817056 17209917))) (.lf 22865606 22865606))) (.spC (.spT (.lf 28714707 28714707) (.lf 31181096 31922279)) (.spT (.lf 28676823 28676823) (.lf 31135399 31876581))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15586241 15586241) (.lf 16808816 17193180)) (.spT (.lf 15576064 15576064) (.lf 16792465 17176829))) (.lf 22835651 22835651)) (.spT (.spC (.spT (.lf 15565929 15565929) (.lf 16792433 17168693)) (.spT (.lf 15555837 15555837) (.lf 16776098 17160526))) (.lf 22805945 22805945))) (.spC (.spT (.lf 28639254 28639254) (.lf 31105156 31836379)) (.spT (.lf 28601998 28601998) (.lf 31059570 31790792)))) (.spT (.spC (.spT (.spC (.spT (.lf 15545787 15545787) (.lf 16767819 17136328)) (.spT (.lf 15535780 15535780) (.lf 16751508 17136328))) (.lf 22776487 22776487)) (.spT (.spC (.spT (.lf 15525814 15525814) (.lf 16751476 17125390)) (.spT (.lf 15515889 15515889) (.lf 16735181 17109095))) (.lf 22747275 22747275))) (.spC (.spT (.lf 28565054 28565054) (.lf 31014131 31744964)) (.spT (.lf 28528417 28528417) (.lf 30983814 31699489)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩) (by decide +kernel) c4_B1a_sub_158_p0 c4_B1a_sub_158_p1) c4_B1a_sub_158_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩) (by decide +kernel) c4_B1a_sub_158_p3 c4_B1a_sub_158_p4) c4_B1a_sub_158_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩) (by decide +kernel) c4_B1a_sub_158_p6 c4_B1a_sub_158_p7) c4_B1a_sub_158_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩) (by decide +kernel) c4_B1a_sub_158_p9 c4_B1a_sub_158_p10) c4_B1a_sub_158_p11)))

private theorem c4_B1a_sub_159_p0 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15506007 15506007) (.lf 16726741 17096319)) (.spT (.lf 15496166 15496166) (.lf 16718606 17088183))) (.lf 22718307 22718307)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_159_p1 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15486366 15486366) (.lf 16710438 17080079)) (.spT (.lf 15476607 15476607) (.lf 16694183 17063824))) (.lf 22689581 22689581)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_159_p2 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28492087 28492087) (.lf 30953274 31653570)) (.spT (.lf 28456061 28456061) (.lf 30907910 31623328))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_159_p3 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15466889 15466889) (.lf 16685984 17055208)) (.spT (.lf 15457212 15457212) (.lf 16677864 17038968))) (.lf 22661096 22661096)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_159_p4 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15447575 15447575) (.lf 16661609 17030888)) (.spT (.lf 15437979 15437979) (.lf 16661609 17022776))) (.lf 22632849 22632849)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_159_p5 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28420336 28420336) (.lf 30877786 31583382)) (.spT (.lf 28384911 28384911) (.lf 30832510 31538106))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_159_p6 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15428423 15428423) (.lf 16645318 17003543)) (.spT (.lf 15418908 15418908) (.lf 16637218 16995443))) (.lf 22604840 22604840)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_159_p7 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15409433 15409433) (.lf 16629083 16987402)) (.spT (.lf 15399997 15399997) (.lf 16612907 16971226))) (.lf 22577066 22577066)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_159_p8 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28349783 28349783) (.lf 30817624 31497800)) (.spT (.lf 28314951 28314951) (.lf 30772481 31452657))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_159_p9 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15390602 15390602) (.lf 16612828 16962651)) (.spT (.lf 15381246 15381246) (.lf 16596667 16954571))) (.lf 22549526 22549526)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_159_p10 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15371930 15371930) (.lf 16588563 16938450)) (.spT (.lf 15362653 15362653) (.lf 16580491 16930378))) (.lf 22522218 22522218)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_159_p11 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28280411 28280411) (.lf 30727456 31420094)) (.spT (.lf 28246163 28246163) (.lf 30697419 31375039))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_159 :
    evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15506007 15506007) (.lf 16726741 17096319)) (.spT (.lf 15496166 15496166) (.lf 16718606 17088183))) (.lf 22718307 22718307)) (.spT (.spC (.spT (.lf 15486366 15486366) (.lf 16710438 17080079)) (.spT (.lf 15476607 15476607) (.lf 16694183 17063824))) (.lf 22689581 22689581))) (.spC (.spT (.lf 28492087 28492087) (.lf 30953274 31653570)) (.spT (.lf 28456061 28456061) (.lf 30907910 31623328)))) (.spT (.spC (.spT (.spC (.spT (.lf 15466889 15466889) (.lf 16685984 17055208)) (.spT (.lf 15457212 15457212) (.lf 16677864 17038968))) (.lf 22661096 22661096)) (.spT (.spC (.spT (.lf 15447575 15447575) (.lf 16661609 17030888)) (.spT (.lf 15437979 15437979) (.lf 16661609 17022776))) (.lf 22632849 22632849))) (.spC (.spT (.lf 28420336 28420336) (.lf 30877786 31583382)) (.spT (.lf 28384911 28384911) (.lf 30832510 31538106))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15428423 15428423) (.lf 16645318 17003543)) (.spT (.lf 15418908 15418908) (.lf 16637218 16995443))) (.lf 22604840 22604840)) (.spT (.spC (.spT (.lf 15409433 15409433) (.lf 16629083 16987402)) (.spT (.lf 15399997 15399997) (.lf 16612907 16971226))) (.lf 22577066 22577066))) (.spC (.spT (.lf 28349783 28349783) (.lf 30817624 31497800)) (.spT (.lf 28314951 28314951) (.lf 30772481 31452657)))) (.spT (.spC (.spT (.spC (.spT (.lf 15390602 15390602) (.lf 16612828 16962651)) (.spT (.lf 15381246 15381246) (.lf 16596667 16954571))) (.lf 22549526 22549526)) (.spT (.spC (.spT (.lf 15371930 15371930) (.lf 16588563 16938450)) (.spT (.lf 15362653 15362653) (.lf 16580491 16930378))) (.lf 22522218 22522218))) (.spC (.spT (.lf 28280411 28280411) (.lf 30727456 31420094)) (.spT (.lf 28246163 28246163) (.lf 30697419 31375039)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩) (by decide +kernel) c4_B1a_sub_159_p0 c4_B1a_sub_159_p1) c4_B1a_sub_159_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩) (by decide +kernel) c4_B1a_sub_159_p3 c4_B1a_sub_159_p4) c4_B1a_sub_159_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩) (by decide +kernel) c4_B1a_sub_159_p6 c4_B1a_sub_159_p7) c4_B1a_sub_159_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩) (by decide +kernel) c4_B1a_sub_159_p9 c4_B1a_sub_159_p10) c4_B1a_sub_159_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 111895009 111895009) (.lf 119980772 124751138)) (.spT (.lf 112205657 112205657) (.lf 120391263 125102988))) (.lf 166465446 166465446)) (.spT (.spC (.spT (.lf 112527811 112527811) (.lf 120803479 125445194)) (.spT (.lf 112861213 112861213) (.lf 121216987 125799629))) (.lf 167589836 167589836))) (.spC (.spT (.spC (.spT (.lf 113205628 113205628) (.lf 121631387 126097772)) (.spT (.lf 113560838 113560838) (.lf 122107439 126514318))) (.lf 168775433 168775433)) (.spT (.spC (.spT (.lf 113926646 113926646) (.lf 122525297 126871907)) (.spT (.lf 114302867 114302867) (.lf 122944904 127291514))) (.lf 170020138 170020138)))) (.spC (.spC (.spT (.spC (.spT (.lf 114689335 114689335) (.lf 123501656 127712821)) (.spT (.lf 115085898 115085898) (.lf 123923781 128074642))) (.lf 171322214 171322214)) (.spT (.spC (.spT (.lf 115492418 115492418) (.lf 124452097 128547409)) (.spT (.lf 115908769 115908769) (.lf 124939667 128913086))) (.lf 172680249 172680249))) (.spC (.spT (.spC (.spT (.lf 116334839 116334839) (.lf 125488968 129432747)) (.spT (.lf 116770528 116770528) (.lf 125980600 129924378))) (.lf 174093113 174093113)) (.spT (.spC (.spT (.lf 117215744 117215744) (.lf 126490910 130314044)) (.spT (.lf 117670410 117670410) (.lf 126985982 130809116))) (.lf 175559937 175559937))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 209998700 209998700) (.lf 225175542 236000696)) (.spT (.lf 211507208 211507208) (.lf 227276885 237659652))) (.lf 310392597 325854635)) (.spT (.spC (.spT (.lf 213090262 213090262) (.lf 228943243 239197463)) (.spT (.lf 214745476 214745476) (.lf 231079746 240996624))) (.lf 325205149 325205149))) (.spC (.spT (.spC (.spT (.lf 216470895 216470895) (.lf 233221176 242809552)) (.spT (.lf 218264950 218264950) (.lf 235283053 244642332))) (.lf 330772211 330772211)) (.spT (.spC (.spT (.lf 220126413 220126413) (.lf 237474503 246590471)) (.spT (.lf 222054367 222054367) (.lf 239691710 248457593))) (.lf 336737875 336737875)))) = true) ∧
    (evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 393054212 415645811) (.lf 433714993 461389189)) (.spT (.lf 400822082 422462787) (.lf 442286435 468246343))) (.spC (.lf 596112083 641532340) (.lf 601397806 646818063))) (.spT (.spC (.spT (.lf 407549304 428585547) (.lf 450680871 475238059)) (.spT (.lf 415571928 435429902) (.lf 459552542 483000770))) (.spC (.lf 625357878 664925726) (.lf 625357878 664925726)))) = true) ∧
    (evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 761727162 827302161) (.lf 917684231 1007884031)) (.spT (.lf 793528892 851940016) (.lf 954286900 1038350898))) (.spC (.spT (.lf 1069580201 1187606817) (.lf 1145659127 1277111436)) (.lf 1168481022 1295368952))) = true) ∧
    (evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1429236779 1631791492) (.lf 1457707632 1648874003)) (.spC (.lf 1731806502 1997727112) (.lf 1731806502 1997727112))) (.spT (.spC (.lf 1980364342 2334715817) (.lf 1980364342 2334715817)) (.spC (.lf 2209497407 2649773780) (.lf 2251440447 2670745300)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15669205 15669205) (.lf 16891063 17286139)) (.spT (.lf 15658683 15658683) (.lf 16882844 17277920))) (.lf 22956990 22956990)) (.spT (.spC (.spT (.lf 15648204 15648204) (.lf 16874588 17260132)) (.spT (.lf 15637768 15637768) (.lf 16858173 17251924))) (.lf 22926274 22926274))) (.spC (.spT (.lf 28791431 28791431) (.lf 31257334 32011308)) (.spT (.lf 28752908 28752908) (.lf 31211524 31965498)))) (.spT (.spC (.spT (.spC (.spT (.lf 15627376 15627376) (.lf 16849853 17234455)) (.spT (.lf 15617028 15617028) (.lf 16833462 17226260))) (.lf 22895813 22895813)) (.spT (.spC (.spT (.lf 15606723 15606723) (.lf 16833430 17209917)) (.spT (.lf 15596460 15596460) (.lf 16817056 17209917))) (.lf 22865606 22865606))) (.spC (.spT (.lf 28714707 28714707) (.lf 31181096 31922279)) (.spT (.lf 28676823 28676823) (.lf 31135399 31876581))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15586241 15586241) (.lf 16808816 17193180)) (.spT (.lf 15576064 15576064) (.lf 16792465 17176829))) (.lf 22835651 22835651)) (.spT (.spC (.spT (.lf 15565929 15565929) (.lf 16792433 17168693)) (.spT (.lf 15555837 15555837) (.lf 16776098 17160526))) (.lf 22805945 22805945))) (.spC (.spT (.lf 28639254 28639254) (.lf 31105156 31836379)) (.spT (.lf 28601998 28601998) (.lf 31059570 31790792)))) (.spT (.spC (.spT (.spC (.spT (.lf 15545787 15545787) (.lf 16767819 17136328)) (.spT (.lf 15535780 15535780) (.lf 16751508 17136328))) (.lf 22776487 22776487)) (.spT (.spC (.spT (.lf 15525814 15525814) (.lf 16751476 17125390)) (.spT (.lf 15515889 15515889) (.lf 16735181 17109095))) (.lf 22747275 22747275))) (.spC (.spT (.lf 28565054 28565054) (.lf 31014131 31744964)) (.spT (.lf 28528417 28528417) (.lf 30983814 31699489)))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15506007 15506007) (.lf 16726741 17096319)) (.spT (.lf 15496166 15496166) (.lf 16718606 17088183))) (.lf 22718307 22718307)) (.spT (.spC (.spT (.lf 15486366 15486366) (.lf 16710438 17080079)) (.spT (.lf 15476607 15476607) (.lf 16694183 17063824))) (.lf 22689581 22689581))) (.spC (.spT (.lf 28492087 28492087) (.lf 30953274 31653570)) (.spT (.lf 28456061 28456061) (.lf 30907910 31623328)))) (.spT (.spC (.spT (.spC (.spT (.lf 15466889 15466889) (.lf 16685984 17055208)) (.spT (.lf 15457212 15457212) (.lf 16677864 17038968))) (.lf 22661096 22661096)) (.spT (.spC (.spT (.lf 15447575 15447575) (.lf 16661609 17030888)) (.spT (.lf 15437979 15437979) (.lf 16661609 17022776))) (.lf 22632849 22632849))) (.spC (.spT (.lf 28420336 28420336) (.lf 30877786 31583382)) (.spT (.lf 28384911 28384911) (.lf 30832510 31538106))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15428423 15428423) (.lf 16645318 17003543)) (.spT (.lf 15418908 15418908) (.lf 16637218 16995443))) (.lf 22604840 22604840)) (.spT (.spC (.spT (.lf 15409433 15409433) (.lf 16629083 16987402)) (.spT (.lf 15399997 15399997) (.lf 16612907 16971226))) (.lf 22577066 22577066))) (.spC (.spT (.lf 28349783 28349783) (.lf 30817624 31497800)) (.spT (.lf 28314951 28314951) (.lf 30772481 31452657)))) (.spT (.spC (.spT (.spC (.spT (.lf 15390602 15390602) (.lf 16612828 16962651)) (.spT (.lf 15381246 15381246) (.lf 16596667 16954571))) (.lf 22549526 22549526)) (.spT (.spC (.spT (.lf 15371930 15371930) (.lf 16588563 16938450)) (.spT (.lf 15362653 15362653) (.lf 16580491 16930378))) (.lf 22522218 22522218))) (.spC (.spT (.lf 28280411 28280411) (.lf 30727456 31420094)) (.spT (.lf 28246163 28246163) (.lf 30697419 31375039)))))) = true) :=
  ⟨c4_B1a_sub_152, c4_B1a_sub_153, c4_B1a_sub_154, c4_B1a_sub_155, c4_B1a_sub_156, c4_B1a_bot_s2_0, c4_B1a_sub_158, c4_B1a_sub_159⟩
