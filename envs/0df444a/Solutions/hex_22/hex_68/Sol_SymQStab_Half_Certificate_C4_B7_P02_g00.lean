-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:23:27.494994+00:00
-- url     : https://prove2.me/submissions/f77fd912-a142-4da8-9290-fe9787a2f304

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

private theorem c4_B7_sub_52_p0 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 41473428 61181460) (.lf 41189918 60735945)) (.spC (.lf 40197322 59546450) (.lf 39883281 59153898))) (.spC (.spC (.lf 39162145 58472525) (.lf 38856191 58013594)) (.spC (.lf 37993688 57002531) (.lf 37696863 56594396)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_52_p1 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 37128288 55822585) (.lf 37019514 55532520)) (.spC (.lf 36660133 54706215) (.spC (.lf 36552730 54455609) (.lf 36552730 54455609)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_52_p2 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 36232996 53675218) (.spC (.lf 36162228 53462915) (.lf 36162228 53462915))) (.spC (.spC (.lf 35951300 53006017) (.lf 35951300 53006017)) (.spC (.lf 35811139 52585534) (.lf 35811139 52585534)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_52_p3 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35642011 52172463) (.lf 35642011 52172463)) (.spC (.lf 35503055 51790336) (.lf 35503055 51790336))) (.spC (.spC (.lf 35364641 51409831) (.lf 35364641 51409831)) (.spC (.lf 35226767 51099615) (.lf 35226767 50996412)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_52_p4 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35157689 50756382) (.spT (.lf 30634360 44211256) (.lf 35089021 50653381))) (.spC (.spT (.lf 30589573 44066507) (.lf 35037722 50499214)) (.spT (.lf 30544786 43922026) (.lf 34986422 50345315)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_52_p5 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30485737 43765039) (.lf 34918786 50175910)) (.spT (.lf 30373023 43621118) (.lf 34867685 50022608))) (.spC (.spT (.lf 30328509 43494348) (.lf 34816585 49886455)) (.spT (.lf 30366855 43415666) (.lf 34782617 49733602)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_52_p6 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30255601 43224285) (.lf 34732887 49601026)) (.spT (.lf 30211324 43098074) (.lf 34682059 49465483))) (.spC (.spT (.lf 30249508 43036550) (.lf 34648206 49330072)) (.spT (.lf 30205219 42910486) (.lf 34597476 49194794)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_52_p7 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30108142 42781227) (.lf 34563607 49059383)) (.spT (.lf 30064060 42604932) (.lf 34513002 48941303))) (.spC (.spT (.lf 30034729 42543639) (.lf 34479330 48806486)) (.spT (.lf 30005398 42431906) (.lf 34445659 48688637)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_52_p8 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29976580 42321405) (.lf 34412577 48572127)) (.spT (.lf 29947306 42142741) (.lf 34378971 48454505))) (.spC (.spT (.lf 29918089 42031409) (.lf 34345430 48337015)) (.spT (.lf 29888873 41936946) (.lf 34311890 48236394)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_52_p9 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29859713 41825830) (.lf 34278414 48119133)) (.spT (.lf 29845133 41728478) (.lf 34261677 48018708))) (.spC (.spT (.lf 29763668 41698109) (.lf 34244939 47918381)) (.spT (.lf 29734630 41603948) (.lf 34211530 47818152)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_52 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 41473428 61181460) (.lf 41189918 60735945)) (.spC (.lf 40197322 59546450) (.lf 39883281 59153898))) (.spC (.spC (.lf 39162145 58472525) (.lf 38856191 58013594)) (.spC (.lf 37993688 57002531) (.lf 37696863 56594396)))) (.spC (.spC (.spC (.lf 37128288 55822585) (.lf 37019514 55532520)) (.spC (.lf 36660133 54706215) (.spC (.lf 36552730 54455609) (.lf 36552730 54455609)))) (.spC (.spC (.lf 36232996 53675218) (.spC (.lf 36162228 53462915) (.lf 36162228 53462915))) (.spC (.spC (.lf 35951300 53006017) (.lf 35951300 53006017)) (.spC (.lf 35811139 52585534) (.lf 35811139 52585534)))))) (.spC (.spC (.spC (.spC (.spC (.lf 35642011 52172463) (.lf 35642011 52172463)) (.spC (.lf 35503055 51790336) (.lf 35503055 51790336))) (.spC (.spC (.lf 35364641 51409831) (.lf 35364641 51409831)) (.spC (.lf 35226767 51099615) (.lf 35226767 50996412)))) (.spC (.spC (.spC (.lf 35157689 50756382) (.spT (.lf 30634360 44211256) (.lf 35089021 50653381))) (.spC (.spT (.lf 30589573 44066507) (.lf 35037722 50499214)) (.spT (.lf 30544786 43922026) (.lf 34986422 50345315)))) (.spC (.spC (.spT (.lf 30485737 43765039) (.lf 34918786 50175910)) (.spT (.lf 30373023 43621118) (.lf 34867685 50022608))) (.spC (.spT (.lf 30328509 43494348) (.lf 34816585 49886455)) (.spT (.lf 30366855 43415666) (.lf 34782617 49733602)))))) (.spC (.spC (.spC (.spC (.spT (.lf 30255601 43224285) (.lf 34732887 49601026)) (.spT (.lf 30211324 43098074) (.lf 34682059 49465483))) (.spC (.spT (.lf 30249508 43036550) (.lf 34648206 49330072)) (.spT (.lf 30205219 42910486) (.lf 34597476 49194794)))) (.spC (.spC (.spT (.lf 30108142 42781227) (.lf 34563607 49059383)) (.spT (.lf 30064060 42604932) (.lf 34513002 48941303))) (.spC (.spT (.lf 30034729 42543639) (.lf 34479330 48806486)) (.spT (.lf 30005398 42431906) (.lf 34445659 48688637))))) (.spC (.spC (.spC (.spT (.lf 29976580 42321405) (.lf 34412577 48572127)) (.spT (.lf 29947306 42142741) (.lf 34378971 48454505))) (.spC (.spT (.lf 29918089 42031409) (.lf 34345430 48337015)) (.spT (.lf 29888873 41936946) (.lf 34311890 48236394)))) (.spC (.spC (.spT (.lf 29859713 41825830) (.lf 34278414 48119133)) (.spT (.lf 29845133 41728478) (.lf 34261677 48018708))) (.spC (.spT (.lf 29763668 41698109) (.lf 34244939 47918381)) (.spT (.lf 29734630 41603948) (.lf 34211530 47818152)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B7_sub_52_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B7_sub_52_p1 c4_B7_sub_52_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B7_sub_52_p3 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B7_sub_52_p4 c4_B7_sub_52_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B7_sub_52_p6 c4_B7_sub_52_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B7_sub_52_p8 c4_B7_sub_52_p9))))

private theorem c4_B7_sub_53_p0 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61183295 90681954) (.lf 71033667 105249405)) (.spT (.lf 60451892 89375665) (.lf 70344020 103939076))) (.spC (.spT (.lf 59631067 88215002) (.lf 69388878 102851718)) (.spT (.lf 58839979 87297843) (.lf 68313082 101574210)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_53_p1 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58034967 86490020) (.lf 67531598 100734966)) (.spT (.lf 57360142 85674606) (.lf 66746347 99884277))) (.spC (.spT (.lf 56685317 84858709) (.lf 65961096 99030038)) (.spT (.lf 56026185 84192586) (.lf 65194106 98199133)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_53_p2 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55323785 83321335) (.lf 64376768 97152282)) (.spT (.lf 54947067 82725925) (.lf 63938405 96212932))) (.spC (.spT (.lf 54733366 82032492) (.lf 63689736 95467046)) (.spT (.lf 54466894 81291700) (.lf 63379659 94660846)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_53_p3 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54254533 80603217) (.lf 63132548 93920239)) (.spT (.lf 54043015 79978276) (.lf 62886417 93243379))) (.spC (.spT (.lf 53832319 79417059) (.lf 62641244 92630446)) (.spT (.lf 53674915 78784102) (.lf 62458082 91958854)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_53_p4 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53511607 78257502) (.lf 62268052 91392170)) (.spT (.lf 53112617 77689007) (.lf 62085982 90785268))) (.spC (.spT (.lf 53008780 77411277) (.lf 61964601 90239886)) (.spT (.lf 52853784 76724291) (.lf 61783418 89756731)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_53_p5 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52725272 76515509) (.lf 61633195 89275506)) (.spT (.lf 52648075 76113076) (.lf 61542956 88854391))) (.spC (.spT (.lf 52545347 75657601) (.lf 61422872 88374055)) (.spT (.lf 52442820 75262941) (.lf 61303022 87954582)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_53_p6 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52367639 74898329) (.lf 61215140 87571776)) (.spT (.lf 52290966 74528502) (.lf 61125513 87183393))) (.spC (.spT (.lf 52239851 74182540) (.lf 61065762 86825061)) (.spT (.lf 52188885 73837416) (.lf 61006185 86467603)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_53_p7 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51925287 73307579) (.lf 60976484 86169806)) (.spT (.lf 51874629 73468851) (.lf 60916995 85842615))) (.spC (.spT (.lf 51823970 73183561) (.lf 60857506 85545241)) (.spT (.lf 51798678 72892583) (.lf 60827805 85248231)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_53 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 61183295 90681954) (.lf 71033667 105249405)) (.spT (.lf 60451892 89375665) (.lf 70344020 103939076))) (.spC (.spT (.lf 59631067 88215002) (.lf 69388878 102851718)) (.spT (.lf 58839979 87297843) (.lf 68313082 101574210)))) (.spC (.spC (.spT (.lf 58034967 86490020) (.lf 67531598 100734966)) (.spT (.lf 57360142 85674606) (.lf 66746347 99884277))) (.spC (.spT (.lf 56685317 84858709) (.lf 65961096 99030038)) (.spT (.lf 56026185 84192586) (.lf 65194106 98199133))))) (.spC (.spC (.spC (.spT (.lf 55323785 83321335) (.lf 64376768 97152282)) (.spT (.lf 54947067 82725925) (.lf 63938405 96212932))) (.spC (.spT (.lf 54733366 82032492) (.lf 63689736 95467046)) (.spT (.lf 54466894 81291700) (.lf 63379659 94660846)))) (.spC (.spC (.spT (.lf 54254533 80603217) (.lf 63132548 93920239)) (.spT (.lf 54043015 79978276) (.lf 62886417 93243379))) (.spC (.spT (.lf 53832319 79417059) (.lf 62641244 92630446)) (.spT (.lf 53674915 78784102) (.lf 62458082 91958854)))))) (.spC (.spC (.spC (.spC (.spT (.lf 53511607 78257502) (.lf 62268052 91392170)) (.spT (.lf 53112617 77689007) (.lf 62085982 90785268))) (.spC (.spT (.lf 53008780 77411277) (.lf 61964601 90239886)) (.spT (.lf 52853784 76724291) (.lf 61783418 89756731)))) (.spC (.spC (.spT (.lf 52725272 76515509) (.lf 61633195 89275506)) (.spT (.lf 52648075 76113076) (.lf 61542956 88854391))) (.spC (.spT (.lf 52545347 75657601) (.lf 61422872 88374055)) (.spT (.lf 52442820 75262941) (.lf 61303022 87954582))))) (.spC (.spC (.spC (.spT (.lf 52367639 74898329) (.lf 61215140 87571776)) (.spT (.lf 52290966 74528502) (.lf 61125513 87183393))) (.spC (.spT (.lf 52239851 74182540) (.lf 61065762 86825061)) (.spT (.lf 52188885 73837416) (.lf 61006185 86467603)))) (.spC (.spC (.spT (.lf 51925287 73307579) (.lf 60976484 86169806)) (.spT (.lf 51874629 73468851) (.lf 60916995 85842615))) (.spC (.spT (.lf 51823970 73183561) (.lf 60857506 85545241)) (.spT (.lf 51798678 72892583) (.lf 60827805 85248231))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B7_sub_53_p0 c4_B7_sub_53_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B7_sub_53_p2 c4_B7_sub_53_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B7_sub_53_p4 c4_B7_sub_53_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B7_sub_53_p6 c4_B7_sub_53_p7)))

private theorem c4_B7_sub_54_p0 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 109567983 162551315) (.lf 128666989 191702430)) (.spT (.lf 107126061 159695426) (.lf 125799411 187214047))) (.spC (.spT (.lf 104473389 156508496) (.lf 123249712 184913703)) (.spT (.lf 102053156 153835458) (.lf 120394506 181582630)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_54_p1 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 100355537 151039213) (.lf 117848703 178660003)) (.spT (.lf 99117796 149074232) (.lf 116931593 176023311))) (.spC (.spT (.lf 98899805 147330626) (.lf 116139220 173643418)) (.spT (.lf 98321443 145220579) (.lf 115460043 171379495)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_54_p2 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 97514204 143386379) (.lf 115039798 169450083)) (.spT (.lf 97181391 141736556) (.lf 114647171 167711305))) (.spC (.spT (.lf 96992322 140671844) (.lf 114424122 166149089)) (.spT (.lf 96708719 139408045) (.lf 114089549 164810796)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_54_p3 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 96169965 138102888) (.lf 113979218 163481074)) (.spT (.lf 96426679 137040414) (.lf 113756820 162369081))) (.spC (.spT (.lf 96204406 136259218) (.lf 113756711 161365679)) (.spT (.lf 96157431 135271662) (.lf 113701166 160365865)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_54 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 109567983 162551315) (.lf 128666989 191702430)) (.spT (.lf 107126061 159695426) (.lf 125799411 187214047))) (.spC (.spT (.lf 104473389 156508496) (.lf 123249712 184913703)) (.spT (.lf 102053156 153835458) (.lf 120394506 181582630)))) (.spC (.spC (.spT (.lf 100355537 151039213) (.lf 117848703 178660003)) (.spT (.lf 99117796 149074232) (.lf 116931593 176023311))) (.spC (.spT (.lf 98899805 147330626) (.lf 116139220 173643418)) (.spT (.lf 98321443 145220579) (.lf 115460043 171379495))))) (.spC (.spC (.spC (.spT (.lf 97514204 143386379) (.lf 115039798 169450083)) (.spT (.lf 97181391 141736556) (.lf 114647171 167711305))) (.spC (.spT (.lf 96992322 140671844) (.lf 114424122 166149089)) (.spT (.lf 96708719 139408045) (.lf 114089549 164810796)))) (.spC (.spC (.spT (.lf 96169965 138102888) (.lf 113979218 163481074)) (.spT (.lf 96426679 137040414) (.lf 113756820 162369081))) (.spC (.spT (.lf 96204406 136259218) (.lf 113756711 161365679)) (.spT (.lf 96157431 135271662) (.lf 113701166 160365865)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B7_sub_54_p0 c4_B7_sub_54_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B7_sub_54_p2 c4_B7_sub_54_p3))

private theorem c4_B7_sub_55_p0 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 203911195 304747217) (.lf 241672528 363277283)) (.spT (.lf 195692126 295951944) (.lf 231931409 351216850))) (.spC (.spT (.lf 188401134 286261448) (.lf 223290233 341211779)) (.spT (.lf 185708237 278553667) (.lf 221122367 332106740)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_55_p1 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 185065796 273004231) (.lf 219337240 325268182)) (.spT (.lf 183918270 268081673) (.lf 218482957 319715341))) (.spC (.spT (.lf 183312704 264085601) (.lf 218270010 315242635)) (.spT (.lf 184165321 261318130) (.lf 218270010 311622547)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_55 :
    evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 203911195 304747217) (.lf 241672528 363277283)) (.spT (.lf 195692126 295951944) (.lf 231931409 351216850))) (.spC (.spT (.lf 188401134 286261448) (.lf 223290233 341211779)) (.spT (.lf 185708237 278553667) (.lf 221122367 332106740)))) (.spC (.spC (.spT (.lf 185065796 273004231) (.lf 219337240 325268182)) (.spT (.lf 183918270 268081673) (.lf 218482957 319715341))) (.spC (.spT (.lf 183312704 264085601) (.lf 218270010 315242635)) (.spT (.lf 184165321 261318130) (.lf 218270010 311622547))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) c4_B7_sub_55_p0 c4_B7_sub_55_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 41473428 61181460) (.lf 41189918 60735945)) (.spC (.lf 40197322 59546450) (.lf 39883281 59153898))) (.spC (.spC (.lf 39162145 58472525) (.lf 38856191 58013594)) (.spC (.lf 37993688 57002531) (.lf 37696863 56594396)))) (.spC (.spC (.spC (.lf 37128288 55822585) (.lf 37019514 55532520)) (.spC (.lf 36660133 54706215) (.spC (.lf 36552730 54455609) (.lf 36552730 54455609)))) (.spC (.spC (.lf 36232996 53675218) (.spC (.lf 36162228 53462915) (.lf 36162228 53462915))) (.spC (.spC (.lf 35951300 53006017) (.lf 35951300 53006017)) (.spC (.lf 35811139 52585534) (.lf 35811139 52585534)))))) (.spC (.spC (.spC (.spC (.spC (.lf 35642011 52172463) (.lf 35642011 52172463)) (.spC (.lf 35503055 51790336) (.lf 35503055 51790336))) (.spC (.spC (.lf 35364641 51409831) (.lf 35364641 51409831)) (.spC (.lf 35226767 51099615) (.lf 35226767 50996412)))) (.spC (.spC (.spC (.lf 35157689 50756382) (.spT (.lf 30634360 44211256) (.lf 35089021 50653381))) (.spC (.spT (.lf 30589573 44066507) (.lf 35037722 50499214)) (.spT (.lf 30544786 43922026) (.lf 34986422 50345315)))) (.spC (.spC (.spT (.lf 30485737 43765039) (.lf 34918786 50175910)) (.spT (.lf 30373023 43621118) (.lf 34867685 50022608))) (.spC (.spT (.lf 30328509 43494348) (.lf 34816585 49886455)) (.spT (.lf 30366855 43415666) (.lf 34782617 49733602)))))) (.spC (.spC (.spC (.spC (.spT (.lf 30255601 43224285) (.lf 34732887 49601026)) (.spT (.lf 30211324 43098074) (.lf 34682059 49465483))) (.spC (.spT (.lf 30249508 43036550) (.lf 34648206 49330072)) (.spT (.lf 30205219 42910486) (.lf 34597476 49194794)))) (.spC (.spC (.spT (.lf 30108142 42781227) (.lf 34563607 49059383)) (.spT (.lf 30064060 42604932) (.lf 34513002 48941303))) (.spC (.spT (.lf 30034729 42543639) (.lf 34479330 48806486)) (.spT (.lf 30005398 42431906) (.lf 34445659 48688637))))) (.spC (.spC (.spC (.spT (.lf 29976580 42321405) (.lf 34412577 48572127)) (.spT (.lf 29947306 42142741) (.lf 34378971 48454505))) (.spC (.spT (.lf 29918089 42031409) (.lf 34345430 48337015)) (.spT (.lf 29888873 41936946) (.lf 34311890 48236394)))) (.spC (.spC (.spT (.lf 29859713 41825830) (.lf 34278414 48119133)) (.spT (.lf 29845133 41728478) (.lf 34261677 48018708))) (.spC (.spT (.lf 29763668 41698109) (.lf 34244939 47918381)) (.spT (.lf 29734630 41603948) (.lf 34211530 47818152)))))))) = true) ∧
    (evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 61183295 90681954) (.lf 71033667 105249405)) (.spT (.lf 60451892 89375665) (.lf 70344020 103939076))) (.spC (.spT (.lf 59631067 88215002) (.lf 69388878 102851718)) (.spT (.lf 58839979 87297843) (.lf 68313082 101574210)))) (.spC (.spC (.spT (.lf 58034967 86490020) (.lf 67531598 100734966)) (.spT (.lf 57360142 85674606) (.lf 66746347 99884277))) (.spC (.spT (.lf 56685317 84858709) (.lf 65961096 99030038)) (.spT (.lf 56026185 84192586) (.lf 65194106 98199133))))) (.spC (.spC (.spC (.spT (.lf 55323785 83321335) (.lf 64376768 97152282)) (.spT (.lf 54947067 82725925) (.lf 63938405 96212932))) (.spC (.spT (.lf 54733366 82032492) (.lf 63689736 95467046)) (.spT (.lf 54466894 81291700) (.lf 63379659 94660846)))) (.spC (.spC (.spT (.lf 54254533 80603217) (.lf 63132548 93920239)) (.spT (.lf 54043015 79978276) (.lf 62886417 93243379))) (.spC (.spT (.lf 53832319 79417059) (.lf 62641244 92630446)) (.spT (.lf 53674915 78784102) (.lf 62458082 91958854)))))) (.spC (.spC (.spC (.spC (.spT (.lf 53511607 78257502) (.lf 62268052 91392170)) (.spT (.lf 53112617 77689007) (.lf 62085982 90785268))) (.spC (.spT (.lf 53008780 77411277) (.lf 61964601 90239886)) (.spT (.lf 52853784 76724291) (.lf 61783418 89756731)))) (.spC (.spC (.spT (.lf 52725272 76515509) (.lf 61633195 89275506)) (.spT (.lf 52648075 76113076) (.lf 61542956 88854391))) (.spC (.spT (.lf 52545347 75657601) (.lf 61422872 88374055)) (.spT (.lf 52442820 75262941) (.lf 61303022 87954582))))) (.spC (.spC (.spC (.spT (.lf 52367639 74898329) (.lf 61215140 87571776)) (.spT (.lf 52290966 74528502) (.lf 61125513 87183393))) (.spC (.spT (.lf 52239851 74182540) (.lf 61065762 86825061)) (.spT (.lf 52188885 73837416) (.lf 61006185 86467603)))) (.spC (.spC (.spT (.lf 51925287 73307579) (.lf 60976484 86169806)) (.spT (.lf 51874629 73468851) (.lf 60916995 85842615))) (.spC (.spT (.lf 51823970 73183561) (.lf 60857506 85545241)) (.spT (.lf 51798678 72892583) (.lf 60827805 85248231))))))) = true) ∧
    (evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 109567983 162551315) (.lf 128666989 191702430)) (.spT (.lf 107126061 159695426) (.lf 125799411 187214047))) (.spC (.spT (.lf 104473389 156508496) (.lf 123249712 184913703)) (.spT (.lf 102053156 153835458) (.lf 120394506 181582630)))) (.spC (.spC (.spT (.lf 100355537 151039213) (.lf 117848703 178660003)) (.spT (.lf 99117796 149074232) (.lf 116931593 176023311))) (.spC (.spT (.lf 98899805 147330626) (.lf 116139220 173643418)) (.spT (.lf 98321443 145220579) (.lf 115460043 171379495))))) (.spC (.spC (.spC (.spT (.lf 97514204 143386379) (.lf 115039798 169450083)) (.spT (.lf 97181391 141736556) (.lf 114647171 167711305))) (.spC (.spT (.lf 96992322 140671844) (.lf 114424122 166149089)) (.spT (.lf 96708719 139408045) (.lf 114089549 164810796)))) (.spC (.spC (.spT (.lf 96169965 138102888) (.lf 113979218 163481074)) (.spT (.lf 96426679 137040414) (.lf 113756820 162369081))) (.spC (.spT (.lf 96204406 136259218) (.lf 113756711 161365679)) (.spT (.lf 96157431 135271662) (.lf 113701166 160365865)))))) = true) ∧
    (evalC4Tree fn4_B7_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 203911195 304747217) (.lf 241672528 363277283)) (.spT (.lf 195692126 295951944) (.lf 231931409 351216850))) (.spC (.spT (.lf 188401134 286261448) (.lf 223290233 341211779)) (.spT (.lf 185708237 278553667) (.lf 221122367 332106740)))) (.spC (.spC (.spT (.lf 185065796 273004231) (.lf 219337240 325268182)) (.spT (.lf 183918270 268081673) (.lf 218482957 319715341))) (.spC (.spT (.lf 183312704 264085601) (.lf 218270010 315242635)) (.spT (.lf 184165321 261318130) (.lf 218270010 311622547))))) = true) :=
  ⟨c4_B7_sub_52, c4_B7_sub_53, c4_B7_sub_54, c4_B7_sub_55⟩
