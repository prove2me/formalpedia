-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P08_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:24:54.883887+00:00
-- url     : https://prove2.me/submissions/f4fad281-8159-4596-96a0-bc16afd2f80d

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_123_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12938059 12938059) (.lf 14009639 14353756)) (.spT (.lf 12926914 12926914) (.lf 14002791 14340061))) (.lf 19179491 19179491)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_123_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12915803 12915803) (.lf 13995890 14323910)) (.spT (.lf 12904726 12904726) (.lf 13982209 14317069))) (.lf 19158716 19158716)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_123_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24177098 24177098) (.lf 29174705 29174705)) (.spT (.lf 24157481 24157481) (.lf 29156246 29156246))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_123_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12893683 12893683) (.lf 13968581 14299464)) (.spT (.lf 12882674 12882674) (.lf 13954927 14285809))) (.lf 19138096 19138096)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_123_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12871698 12871698) (.lf 13945281 14287281)) (.spT (.lf 12860756 12860756) (.lf 13938485 14273689))) (.lf 19117629 19117629)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_123_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24138034 24138034) (.lf 29137971 29137971)) (.spT (.lf 24118755 24118755) (.lf 29119880 29119880))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_123_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12849847 12849847) (.lf 13925417 14260874)) (.spT (.lf 12838971 12838971) (.lf 13911792 14240435))) (.lf 19097315 19097315)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_123_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12828128 12828128) (.lf 13902189 14237670)) (.spT (.lf 12817318 12817318) (.lf 13895414 14224120))) (.lf 19077151 19077151)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_123_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24099643 24099643) (.lf 29101970 29101970)) (.spT (.lf 24080696 24080696) (.lf 29084241 29084241))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_123_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12806541 12806541) (.lf 13888636 14215201)) (.spT (.lf 12795796 12795796) (.lf 13875099 14201665))) (.lf 19057136 19057136)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_123_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12785084 12785084) (.lf 13868261 14196158)) (.spT (.lf 12774404 12774404) (.lf 13854744 14182642))) (.lf 19037270 19037270)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_123_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24061913 24061913) (.lf 29066691 29066691)) (.spT (.lf 24043294 24043294) (.lf 29049318 29049318))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_123 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12938059 12938059) (.lf 14009639 14353756)) (.spT (.lf 12926914 12926914) (.lf 14002791 14340061))) (.lf 19179491 19179491)) (.spT (.spC (.spT (.lf 12915803 12915803) (.lf 13995890 14323910)) (.spT (.lf 12904726 12904726) (.lf 13982209 14317069))) (.lf 19158716 19158716))) (.spC (.spT (.lf 24177098 24177098) (.lf 29174705 29174705)) (.spT (.lf 24157481 24157481) (.lf 29156246 29156246)))) (.spT (.spC (.spT (.spC (.spT (.lf 12893683 12893683) (.lf 13968581 14299464)) (.spT (.lf 12882674 12882674) (.lf 13954927 14285809))) (.lf 19138096 19138096)) (.spT (.spC (.spT (.lf 12871698 12871698) (.lf 13945281 14287281)) (.spT (.lf 12860756 12860756) (.lf 13938485 14273689))) (.lf 19117629 19117629))) (.spC (.spT (.lf 24138034 24138034) (.lf 29137971 29137971)) (.spT (.lf 24118755 24118755) (.lf 29119880 29119880))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12849847 12849847) (.lf 13925417 14260874)) (.spT (.lf 12838971 12838971) (.lf 13911792 14240435))) (.lf 19097315 19097315)) (.spT (.spC (.spT (.lf 12828128 12828128) (.lf 13902189 14237670)) (.spT (.lf 12817318 12817318) (.lf 13895414 14224120))) (.lf 19077151 19077151))) (.spC (.spT (.lf 24099643 24099643) (.lf 29101970 29101970)) (.spT (.lf 24080696 24080696) (.lf 29084241 29084241)))) (.spT (.spC (.spT (.spC (.spT (.lf 12806541 12806541) (.lf 13888636 14215201)) (.spT (.lf 12795796 12795796) (.lf 13875099 14201665))) (.lf 19057136 19057136)) (.spT (.spC (.spT (.lf 12785084 12785084) (.lf 13868261 14196158)) (.spT (.lf 12774404 12774404) (.lf 13854744 14182642))) (.lf 19037270 19037270))) (.spC (.spT (.lf 24061913 24061913) (.lf 29066691 29066691)) (.spT (.lf 24043294 24043294) (.lf 29049318 29049318)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩) (by decide +kernel) c4_B0c_sub_123_p0 c4_B0c_sub_123_p1) c4_B0c_sub_123_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩) (by decide +kernel) c4_B0c_sub_123_p3 c4_B0c_sub_123_p4) c4_B0c_sub_123_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩) (by decide +kernel) c4_B0c_sub_123_p6 c4_B0c_sub_123_p7) c4_B0c_sub_123_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩) (by decide +kernel) c4_B0c_sub_123_p9 c4_B0c_sub_123_p10) c4_B0c_sub_123_p11)))

private theorem c4_B0c_sub_124_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12763757 12763757) (.lf 13845123 14174292)) (.spT (.lf 12753141 12753141) (.lf 13831622 14160791))) (.lf 19017551 19017551)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_124_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12742558 12742558) (.lf 13824898 14154122)) (.spT (.lf 12732006 12732006) (.lf 13811411 14140635))) (.lf 18997978 18997978)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_124_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24024836 24024836) (.lf 29032121 29032121)) (.spT (.lf 24006538 24006538) (.lf 29015098 29015098))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_124_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12721486 12721486) (.lf 13804667 14127431)) (.spT (.lf 12710998 12710998) (.lf 13797933 14120697))) (.lf 18978550 18978550)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_124_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12700541 12700541) (.lf 13784484 14107311)) (.spT (.lf 12690115 12690115) (.lf 13777757 14100584))) (.lf 18959266 18959266)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_124_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23988400 23988400) (.lf 28998249 28998249)) (.spT (.lf 23970419 23970419) (.lf 28981572 28981572))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_124_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12679721 12679721) (.lf 13764289 14087417)) (.spT (.lf 12669357 12669357) (.lf 13750847 14073975))) (.lf 18940123 18940123)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_124_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12659025 12659025) (.lf 13744166 14067417)) (.spT (.lf 12648723 12648723) (.lf 13737458 14054002))) (.lf 18921123 18921123)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_124_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23952594 23952594) (.lf 28965065 28965065)) (.spT (.lf 23934925 23934925) (.lf 28948727 28948727))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_124_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12638452 12638452) (.lf 13724036 14043883)) (.spT (.lf 12628212 12628212) (.lf 13717332 14037178))) (.lf 18902262 18902262)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_124_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12618002 12618002) (.lf 13703949 14023851)) (.spT (.lf 12607822 12607822) (.lf 13697251 14017153))) (.lf 18883541 18883541)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_124_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23917410 23917410) (.lf 28932557 28932557)) (.spT (.lf 23900047 23900047) (.lf 28916554 28916554))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_124 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12763757 12763757) (.lf 13845123 14174292)) (.spT (.lf 12753141 12753141) (.lf 13831622 14160791))) (.lf 19017551 19017551)) (.spT (.spC (.spT (.lf 12742558 12742558) (.lf 13824898 14154122)) (.spT (.lf 12732006 12732006) (.lf 13811411 14140635))) (.lf 18997978 18997978))) (.spC (.spT (.lf 24024836 24024836) (.lf 29032121 29032121)) (.spT (.lf 24006538 24006538) (.lf 29015098 29015098)))) (.spT (.spC (.spT (.spC (.spT (.lf 12721486 12721486) (.lf 13804667 14127431)) (.spT (.lf 12710998 12710998) (.lf 13797933 14120697))) (.lf 18978550 18978550)) (.spT (.spC (.spT (.lf 12700541 12700541) (.lf 13784484 14107311)) (.spT (.lf 12690115 12690115) (.lf 13777757 14100584))) (.lf 18959266 18959266))) (.spC (.spT (.lf 23988400 23988400) (.lf 28998249 28998249)) (.spT (.lf 23970419 23970419) (.lf 28981572 28981572))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12679721 12679721) (.lf 13764289 14087417)) (.spT (.lf 12669357 12669357) (.lf 13750847 14073975))) (.lf 18940123 18940123)) (.spT (.spC (.spT (.lf 12659025 12659025) (.lf 13744166 14067417)) (.spT (.lf 12648723 12648723) (.lf 13737458 14054002))) (.lf 18921123 18921123))) (.spC (.spT (.lf 23952594 23952594) (.lf 28965065 28965065)) (.spT (.lf 23934925 23934925) (.lf 28948727 28948727)))) (.spT (.spC (.spT (.spC (.spT (.lf 12638452 12638452) (.lf 13724036 14043883)) (.spT (.lf 12628212 12628212) (.lf 13717332 14037178))) (.lf 18902262 18902262)) (.spT (.spC (.spT (.lf 12618002 12618002) (.lf 13703949 14023851)) (.spT (.lf 12607822 12607822) (.lf 13697251 14017153))) (.lf 18883541 18883541))) (.spC (.spT (.lf 23917410 23917410) (.lf 28932557 28932557)) (.spT (.lf 23900047 23900047) (.lf 28916554 28916554)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩) (by decide +kernel) c4_B0c_sub_124_p0 c4_B0c_sub_124_p1) c4_B0c_sub_124_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩) (by decide +kernel) c4_B0c_sub_124_p3 c4_B0c_sub_124_p4) c4_B0c_sub_124_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩) (by decide +kernel) c4_B0c_sub_124_p6 c4_B0c_sub_124_p7) c4_B0c_sub_124_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩) (by decide +kernel) c4_B0c_sub_124_p9 c4_B0c_sub_124_p10) c4_B0c_sub_124_p11)))

private theorem c4_B0c_sub_125_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12597672 12597672) (.lf 13684545 14003042)) (.spT (.lf 12587553 12587553) (.lf 13677856 13996353))) (.lf 18864958 18864958)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_125_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12577463 12577463) (.lf 13659677 13979464)) (.spT (.lf 12567404 12567404) (.lf 13659677 13972801))) (.lf 18846511 18846511)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_125_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23882837 23882837) (.lf 28900716 28900716)) (.spT (.lf 23865777 23865777) (.lf 28885042 28885042))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_125_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12557374 12557374) (.lf 13646344 13958499)) (.spT (.lf 12547373 12547373) (.lf 13639687 13951842))) (.lf 18828201 18828201)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_125_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12537402 12537402) (.lf 13626360 13945227)) (.spT (.lf 12527461 12527461) (.lf 13619710 13931927))) (.lf 18810025 18810025)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_125_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23848866 23848866) (.lf 28869531 28869531)) (.spT (.lf 23832103 23832103) (.lf 28854181 28854181))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_125_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12517549 12517549) (.lf 13611538 13924079)) (.spT (.lf 12507665 12507665) (.lf 13598252 13910793))) (.lf 18569268 19007489)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_125_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12497811 12497811) (.lf 13591638 13904271)) (.spT (.lf 12487986 12487986) (.lf 13578371 13891004))) (.lf 18542120 18980249)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_125_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23815487 23815487) (.lf 28838992 28838992)) (.spT (.lf 23799018 23799018) (.lf 28823961 28823961))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_125_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12478189 12478189) (.lf 13571738 13882127)) (.spT (.lf 12468421 12468421) (.lf 13565111 13875500))) (.lf 18524012 18959775)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_125_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12458682 12458682) (.lf 13551871 13862320)) (.spT (.lf 12448971 12448971) (.lf 13545250 13855700))) (.lf 18505931 18941632)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_125_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23782693 23782693) (.lf 28809089 28809089)) (.spT (.lf 23766512 23766512) (.lf 28794373 28794373))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_125 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12597672 12597672) (.lf 13684545 14003042)) (.spT (.lf 12587553 12587553) (.lf 13677856 13996353))) (.lf 18864958 18864958)) (.spT (.spC (.spT (.lf 12577463 12577463) (.lf 13659677 13979464)) (.spT (.lf 12567404 12567404) (.lf 13659677 13972801))) (.lf 18846511 18846511))) (.spC (.spT (.lf 23882837 23882837) (.lf 28900716 28900716)) (.spT (.lf 23865777 23865777) (.lf 28885042 28885042)))) (.spT (.spC (.spT (.spC (.spT (.lf 12557374 12557374) (.lf 13646344 13958499)) (.spT (.lf 12547373 12547373) (.lf 13639687 13951842))) (.lf 18828201 18828201)) (.spT (.spC (.spT (.lf 12537402 12537402) (.lf 13626360 13945227)) (.spT (.lf 12527461 12527461) (.lf 13619710 13931927))) (.lf 18810025 18810025))) (.spC (.spT (.lf 23848866 23848866) (.lf 28869531 28869531)) (.spT (.lf 23832103 23832103) (.lf 28854181 28854181))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12517549 12517549) (.lf 13611538 13924079)) (.spT (.lf 12507665 12507665) (.lf 13598252 13910793))) (.lf 18569268 19007489)) (.spT (.spC (.spT (.lf 12497811 12497811) (.lf 13591638 13904271)) (.spT (.lf 12487986 12487986) (.lf 13578371 13891004))) (.lf 18542120 18980249))) (.spC (.spT (.lf 23815487 23815487) (.lf 28838992 28838992)) (.spT (.lf 23799018 23799018) (.lf 28823961 28823961)))) (.spT (.spC (.spT (.spC (.spT (.lf 12478189 12478189) (.lf 13571738 13882127)) (.spT (.lf 12468421 12468421) (.lf 13565111 13875500))) (.lf 18524012 18959775)) (.spT (.spC (.spT (.lf 12458682 12458682) (.lf 13551871 13862320)) (.spT (.lf 12448971 12448971) (.lf 13545250 13855700))) (.lf 18505931 18941632))) (.spC (.spT (.lf 23782693 23782693) (.lf 28809089 28809089)) (.spT (.lf 23766512 23766512) (.lf 28794373 28794373)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩) (by decide +kernel) c4_B0c_sub_125_p0 c4_B0c_sub_125_p1) c4_B0c_sub_125_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩) (by decide +kernel) c4_B0c_sub_125_p3 c4_B0c_sub_125_p4) c4_B0c_sub_125_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩) (by decide +kernel) c4_B0c_sub_125_p6 c4_B0c_sub_125_p7) c4_B0c_sub_125_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩) (by decide +kernel) c4_B0c_sub_125_p9 c4_B0c_sub_125_p10) c4_B0c_sub_125_p11)))

private theorem c4_B0c_sub_126_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12439289 12439289) (.lf 13532111 13841924)) (.spT (.lf 12429634 12429634) (.lf 13525516 13835330))) (.spC (.lf 18507855 18937837) (.lf 18507855 18937837))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_126_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12420008 12420008) (.lf 13518921 13828791)) (.spT (.lf 12410410 12410410) (.lf 13505745 13815615))) (.spC (.lf 18489816 18919737) (.lf 18489816 18919737))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_126_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23750473 23750473) (.lf 28779813 28779813)) (.spT (.lf 23734576 23734576) (.lf 28765407 28765407))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_126_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12400840 12400840) (.lf 13499125 13804427)) (.spT (.lf 12391297 12391297) (.lf 13492543 13797845))) (.spC (.lf 18471742 18901853) (.lf 18453703 18883815))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_126_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12381782 12381782) (.lf 13479392 13784755)) (.spT (.lf 12372295 12372295) (.lf 13472817 13778180))) (.spC (.lf 18453739 18883789) (.lf 18444728 18874778))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_126_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23718819 23718819) (.lf 28751154 28751154)) (.spT (.lf 23703202 23703202) (.lf 28737054 28737054))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_126_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12362835 12362835) (.lf 13466235 13768137)) (.spT (.lf 12353402 12353402) (.lf 13453097 13755000))) (.spC (.lf 18435726 18855625) (.lf 18426724 18855625))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_126_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12343997 12343997) (.lf 13446535 13748491)) (.spT (.lf 12334619 12334619) (.lf 14853274 14853274))) (.spC (.lf 18417740 18837578) (.spT (.lf 17371930 17371930) (.lf 18408747 18837578)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_126_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23687723 23687723) (.lf 28723104 28723104)) (.spT (.lf 23672382 23672382) (.lf 28709305 28709305))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_126_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12325268 12325268) (.lf 14844312 14844312)) (.spT (.lf 12315944 12315944) (.lf 13420291 13722553))) (.spC (.lf 18399754 18819782) (.spT (.lf 17354812 17354812) (.lf 18390770 18819782)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_126_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12306647 12306647) (.lf 14826472 14826472)) (.spT (.lf 12297376 12297376) (.lf 14817595 14817595))) (.spC (.spT (.lf 17346298 17346298) (.lf 18381803 18810746)) (.spT (.lf 17337814 17337814) (.lf 18381803 18801770)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_126_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23657177 23657177) (.lf 28695654 28695654)) (.spT (.lf 23642107 23642107) (.lf 28682151 28682151))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_126 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12439289 12439289) (.lf 13532111 13841924)) (.spT (.lf 12429634 12429634) (.lf 13525516 13835330))) (.spC (.lf 18507855 18937837) (.lf 18507855 18937837))) (.spT (.spC (.spT (.lf 12420008 12420008) (.lf 13518921 13828791)) (.spT (.lf 12410410 12410410) (.lf 13505745 13815615))) (.spC (.lf 18489816 18919737) (.lf 18489816 18919737)))) (.spC (.spT (.lf 23750473 23750473) (.lf 28779813 28779813)) (.spT (.lf 23734576 23734576) (.lf 28765407 28765407)))) (.spT (.spC (.spT (.spC (.spT (.lf 12400840 12400840) (.lf 13499125 13804427)) (.spT (.lf 12391297 12391297) (.lf 13492543 13797845))) (.spC (.lf 18471742 18901853) (.lf 18453703 18883815))) (.spT (.spC (.spT (.lf 12381782 12381782) (.lf 13479392 13784755)) (.spT (.lf 12372295 12372295) (.lf 13472817 13778180))) (.spC (.lf 18453739 18883789) (.lf 18444728 18874778)))) (.spC (.spT (.lf 23718819 23718819) (.lf 28751154 28751154)) (.spT (.lf 23703202 23703202) (.lf 28737054 28737054))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12362835 12362835) (.lf 13466235 13768137)) (.spT (.lf 12353402 12353402) (.lf 13453097 13755000))) (.spC (.lf 18435726 18855625) (.lf 18426724 18855625))) (.spT (.spC (.spT (.lf 12343997 12343997) (.lf 13446535 13748491)) (.spT (.lf 12334619 12334619) (.lf 14853274 14853274))) (.spC (.lf 18417740 18837578) (.spT (.lf 17371930 17371930) (.lf 18408747 18837578))))) (.spC (.spT (.lf 23687723 23687723) (.lf 28723104 28723104)) (.spT (.lf 23672382 23672382) (.lf 28709305 28709305)))) (.spT (.spC (.spT (.spC (.spT (.lf 12325268 12325268) (.lf 14844312 14844312)) (.spT (.lf 12315944 12315944) (.lf 13420291 13722553))) (.spC (.lf 18399754 18819782) (.spT (.lf 17354812 17354812) (.lf 18390770 18819782)))) (.spT (.spC (.spT (.lf 12306647 12306647) (.lf 14826472 14826472)) (.spT (.lf 12297376 12297376) (.lf 14817595 14817595))) (.spC (.spT (.lf 17346298 17346298) (.lf 18381803 18810746)) (.spT (.lf 17337814 17337814) (.lf 18381803 18801770))))) (.spC (.spT (.lf 23657177 23657177) (.lf 28695654 28695654)) (.spT (.lf 23642107 23642107) (.lf 28682151 28682151)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩) (by decide +kernel) c4_B0c_sub_126_p0 c4_B0c_sub_126_p1) c4_B0c_sub_126_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩) (by decide +kernel) c4_B0c_sub_126_p3 c4_B0c_sub_126_p4) c4_B0c_sub_126_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩) (by decide +kernel) c4_B0c_sub_126_p6 c4_B0c_sub_126_p7) c4_B0c_sub_126_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩) (by decide +kernel) c4_B0c_sub_126_p9 c4_B0c_sub_126_p10) c4_B0c_sub_126_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12938059 12938059) (.lf 14009639 14353756)) (.spT (.lf 12926914 12926914) (.lf 14002791 14340061))) (.lf 19179491 19179491)) (.spT (.spC (.spT (.lf 12915803 12915803) (.lf 13995890 14323910)) (.spT (.lf 12904726 12904726) (.lf 13982209 14317069))) (.lf 19158716 19158716))) (.spC (.spT (.lf 24177098 24177098) (.lf 29174705 29174705)) (.spT (.lf 24157481 24157481) (.lf 29156246 29156246)))) (.spT (.spC (.spT (.spC (.spT (.lf 12893683 12893683) (.lf 13968581 14299464)) (.spT (.lf 12882674 12882674) (.lf 13954927 14285809))) (.lf 19138096 19138096)) (.spT (.spC (.spT (.lf 12871698 12871698) (.lf 13945281 14287281)) (.spT (.lf 12860756 12860756) (.lf 13938485 14273689))) (.lf 19117629 19117629))) (.spC (.spT (.lf 24138034 24138034) (.lf 29137971 29137971)) (.spT (.lf 24118755 24118755) (.lf 29119880 29119880))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12849847 12849847) (.lf 13925417 14260874)) (.spT (.lf 12838971 12838971) (.lf 13911792 14240435))) (.lf 19097315 19097315)) (.spT (.spC (.spT (.lf 12828128 12828128) (.lf 13902189 14237670)) (.spT (.lf 12817318 12817318) (.lf 13895414 14224120))) (.lf 19077151 19077151))) (.spC (.spT (.lf 24099643 24099643) (.lf 29101970 29101970)) (.spT (.lf 24080696 24080696) (.lf 29084241 29084241)))) (.spT (.spC (.spT (.spC (.spT (.lf 12806541 12806541) (.lf 13888636 14215201)) (.spT (.lf 12795796 12795796) (.lf 13875099 14201665))) (.lf 19057136 19057136)) (.spT (.spC (.spT (.lf 12785084 12785084) (.lf 13868261 14196158)) (.spT (.lf 12774404 12774404) (.lf 13854744 14182642))) (.lf 19037270 19037270))) (.spC (.spT (.lf 24061913 24061913) (.lf 29066691 29066691)) (.spT (.lf 24043294 24043294) (.lf 29049318 29049318)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12763757 12763757) (.lf 13845123 14174292)) (.spT (.lf 12753141 12753141) (.lf 13831622 14160791))) (.lf 19017551 19017551)) (.spT (.spC (.spT (.lf 12742558 12742558) (.lf 13824898 14154122)) (.spT (.lf 12732006 12732006) (.lf 13811411 14140635))) (.lf 18997978 18997978))) (.spC (.spT (.lf 24024836 24024836) (.lf 29032121 29032121)) (.spT (.lf 24006538 24006538) (.lf 29015098 29015098)))) (.spT (.spC (.spT (.spC (.spT (.lf 12721486 12721486) (.lf 13804667 14127431)) (.spT (.lf 12710998 12710998) (.lf 13797933 14120697))) (.lf 18978550 18978550)) (.spT (.spC (.spT (.lf 12700541 12700541) (.lf 13784484 14107311)) (.spT (.lf 12690115 12690115) (.lf 13777757 14100584))) (.lf 18959266 18959266))) (.spC (.spT (.lf 23988400 23988400) (.lf 28998249 28998249)) (.spT (.lf 23970419 23970419) (.lf 28981572 28981572))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12679721 12679721) (.lf 13764289 14087417)) (.spT (.lf 12669357 12669357) (.lf 13750847 14073975))) (.lf 18940123 18940123)) (.spT (.spC (.spT (.lf 12659025 12659025) (.lf 13744166 14067417)) (.spT (.lf 12648723 12648723) (.lf 13737458 14054002))) (.lf 18921123 18921123))) (.spC (.spT (.lf 23952594 23952594) (.lf 28965065 28965065)) (.spT (.lf 23934925 23934925) (.lf 28948727 28948727)))) (.spT (.spC (.spT (.spC (.spT (.lf 12638452 12638452) (.lf 13724036 14043883)) (.spT (.lf 12628212 12628212) (.lf 13717332 14037178))) (.lf 18902262 18902262)) (.spT (.spC (.spT (.lf 12618002 12618002) (.lf 13703949 14023851)) (.spT (.lf 12607822 12607822) (.lf 13697251 14017153))) (.lf 18883541 18883541))) (.spC (.spT (.lf 23917410 23917410) (.lf 28932557 28932557)) (.spT (.lf 23900047 23900047) (.lf 28916554 28916554)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12597672 12597672) (.lf 13684545 14003042)) (.spT (.lf 12587553 12587553) (.lf 13677856 13996353))) (.lf 18864958 18864958)) (.spT (.spC (.spT (.lf 12577463 12577463) (.lf 13659677 13979464)) (.spT (.lf 12567404 12567404) (.lf 13659677 13972801))) (.lf 18846511 18846511))) (.spC (.spT (.lf 23882837 23882837) (.lf 28900716 28900716)) (.spT (.lf 23865777 23865777) (.lf 28885042 28885042)))) (.spT (.spC (.spT (.spC (.spT (.lf 12557374 12557374) (.lf 13646344 13958499)) (.spT (.lf 12547373 12547373) (.lf 13639687 13951842))) (.lf 18828201 18828201)) (.spT (.spC (.spT (.lf 12537402 12537402) (.lf 13626360 13945227)) (.spT (.lf 12527461 12527461) (.lf 13619710 13931927))) (.lf 18810025 18810025))) (.spC (.spT (.lf 23848866 23848866) (.lf 28869531 28869531)) (.spT (.lf 23832103 23832103) (.lf 28854181 28854181))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12517549 12517549) (.lf 13611538 13924079)) (.spT (.lf 12507665 12507665) (.lf 13598252 13910793))) (.lf 18569268 19007489)) (.spT (.spC (.spT (.lf 12497811 12497811) (.lf 13591638 13904271)) (.spT (.lf 12487986 12487986) (.lf 13578371 13891004))) (.lf 18542120 18980249))) (.spC (.spT (.lf 23815487 23815487) (.lf 28838992 28838992)) (.spT (.lf 23799018 23799018) (.lf 28823961 28823961)))) (.spT (.spC (.spT (.spC (.spT (.lf 12478189 12478189) (.lf 13571738 13882127)) (.spT (.lf 12468421 12468421) (.lf 13565111 13875500))) (.lf 18524012 18959775)) (.spT (.spC (.spT (.lf 12458682 12458682) (.lf 13551871 13862320)) (.spT (.lf 12448971 12448971) (.lf 13545250 13855700))) (.lf 18505931 18941632))) (.spC (.spT (.lf 23782693 23782693) (.lf 28809089 28809089)) (.spT (.lf 23766512 23766512) (.lf 28794373 28794373)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12439289 12439289) (.lf 13532111 13841924)) (.spT (.lf 12429634 12429634) (.lf 13525516 13835330))) (.spC (.lf 18507855 18937837) (.lf 18507855 18937837))) (.spT (.spC (.spT (.lf 12420008 12420008) (.lf 13518921 13828791)) (.spT (.lf 12410410 12410410) (.lf 13505745 13815615))) (.spC (.lf 18489816 18919737) (.lf 18489816 18919737)))) (.spC (.spT (.lf 23750473 23750473) (.lf 28779813 28779813)) (.spT (.lf 23734576 23734576) (.lf 28765407 28765407)))) (.spT (.spC (.spT (.spC (.spT (.lf 12400840 12400840) (.lf 13499125 13804427)) (.spT (.lf 12391297 12391297) (.lf 13492543 13797845))) (.spC (.lf 18471742 18901853) (.lf 18453703 18883815))) (.spT (.spC (.spT (.lf 12381782 12381782) (.lf 13479392 13784755)) (.spT (.lf 12372295 12372295) (.lf 13472817 13778180))) (.spC (.lf 18453739 18883789) (.lf 18444728 18874778)))) (.spC (.spT (.lf 23718819 23718819) (.lf 28751154 28751154)) (.spT (.lf 23703202 23703202) (.lf 28737054 28737054))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12362835 12362835) (.lf 13466235 13768137)) (.spT (.lf 12353402 12353402) (.lf 13453097 13755000))) (.spC (.lf 18435726 18855625) (.lf 18426724 18855625))) (.spT (.spC (.spT (.lf 12343997 12343997) (.lf 13446535 13748491)) (.spT (.lf 12334619 12334619) (.lf 14853274 14853274))) (.spC (.lf 18417740 18837578) (.spT (.lf 17371930 17371930) (.lf 18408747 18837578))))) (.spC (.spT (.lf 23687723 23687723) (.lf 28723104 28723104)) (.spT (.lf 23672382 23672382) (.lf 28709305 28709305)))) (.spT (.spC (.spT (.spC (.spT (.lf 12325268 12325268) (.lf 14844312 14844312)) (.spT (.lf 12315944 12315944) (.lf 13420291 13722553))) (.spC (.lf 18399754 18819782) (.spT (.lf 17354812 17354812) (.lf 18390770 18819782)))) (.spT (.spC (.spT (.lf 12306647 12306647) (.lf 14826472 14826472)) (.spT (.lf 12297376 12297376) (.lf 14817595 14817595))) (.spC (.spT (.lf 17346298 17346298) (.lf 18381803 18810746)) (.spT (.lf 17337814 17337814) (.lf 18381803 18801770))))) (.spC (.spT (.lf 23657177 23657177) (.lf 28695654 28695654)) (.spT (.lf 23642107 23642107) (.lf 28682151 28682151)))))) = true) :=
  ⟨c4_B0c_sub_123, c4_B0c_sub_124, c4_B0c_sub_125, c4_B0c_sub_126⟩
