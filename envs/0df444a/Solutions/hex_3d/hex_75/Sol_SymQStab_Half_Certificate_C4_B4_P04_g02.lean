-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P04_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:26:20.059045+00:00
-- url     : https://prove2.me/submissions/9fd3a6e0-aebb-4039-9dec-a80c4a06225a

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_94_p0 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45423386 45423386) (.lf 46947826 52794497)) (.spT (.lf 45423943 45423943) (.lf 46993696 52794497))) (.spC (.spT (.lf 45426183 45426183) (.lf 47016631 52771551)) (.spT (.lf 45430080 45430080) (.lf 47062568 52771551)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_94_p1 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45435608 45435608) (.lf 47108550 52748605)) (.spT (.lf 45442742 45442742) (.lf 47154577 52748605))) (.spC (.spT (.lf 45451458 45451458) (.lf 47200649 52748605)) (.spT (.lf 45461732 45461732) (.lf 47246766 52748605)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_94_p2 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45473542 45473542) (.lf 47292930 52748402)) (.spT (.lf 45486866 45486866) (.lf 47339137 52725299))) (.spC (.spT (.lf 45501682 45501682) (.lf 47385389 52725276)) (.spT (.lf 45517972 45517972) (.lf 47431686 52748425)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_94_p3 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45535714 45535714) (.lf 47501076 52748470)) (.spT (.lf 45554890 45554890) (.lf 47547487 52748470))) (.spC (.spT (.lf 45575481 45575481) (.lf 47617216 52771709)) (.spT (.lf 45597470 45597470) (.lf 47663740 52771709)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_94_p4 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45620839 45620839) (.lf 47732333 52794134)) (.spT (.lf 45645573 45645573) (.lf 47778970 52794134))) (.spC (.spT (.lf 45671654 45671654) (.lf 47848981 52817475)) (.spT (.lf 45699067 45699067) (.lf 47895732 52817475)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_94_p5 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45727799 45727799) (.lf 47965892 52840884)) (.spT (.lf 45757833 45757833) (.lf 48036223 52864328))) (.spC (.spT (.lf 45789156 45789156) (.lf 48106554 52887749)) (.spT (.lf 45821755 45821755) (.lf 48177092 52911261)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_94_p6 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45855617 45855617) (.lf 48247761 52934867)) (.spT (.lf 45890729 45890729) (.lf 48318471 52958437))) (.spC (.spT (.lf 45927079 45927079) (.lf 48389319 52982042)) (.spT (.lf 45964656 45964656) (.lf 48460237 53005681)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_94_p7 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46003448 46003448) (.lf 48531305 53053029)) (.spT (.lf 46043445 46043445) (.lf 48602465 53076749))) (.spC (.spT (.lf 46084635 46084635) (.lf 48673626 53100469)) (.spT (.lf 46127010 46127010) (.lf 48768784 53148048)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_94 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 45423386 45423386) (.lf 46947826 52794497)) (.spT (.lf 45423943 45423943) (.lf 46993696 52794497))) (.spC (.spT (.lf 45426183 45426183) (.lf 47016631 52771551)) (.spT (.lf 45430080 45430080) (.lf 47062568 52771551)))) (.spC (.spC (.spT (.lf 45435608 45435608) (.lf 47108550 52748605)) (.spT (.lf 45442742 45442742) (.lf 47154577 52748605))) (.spC (.spT (.lf 45451458 45451458) (.lf 47200649 52748605)) (.spT (.lf 45461732 45461732) (.lf 47246766 52748605))))) (.spC (.spC (.spC (.spT (.lf 45473542 45473542) (.lf 47292930 52748402)) (.spT (.lf 45486866 45486866) (.lf 47339137 52725299))) (.spC (.spT (.lf 45501682 45501682) (.lf 47385389 52725276)) (.spT (.lf 45517972 45517972) (.lf 47431686 52748425)))) (.spC (.spC (.spT (.lf 45535714 45535714) (.lf 47501076 52748470)) (.spT (.lf 45554890 45554890) (.lf 47547487 52748470))) (.spC (.spT (.lf 45575481 45575481) (.lf 47617216 52771709)) (.spT (.lf 45597470 45597470) (.lf 47663740 52771709)))))) (.spC (.spC (.spC (.spC (.spT (.lf 45620839 45620839) (.lf 47732333 52794134)) (.spT (.lf 45645573 45645573) (.lf 47778970 52794134))) (.spC (.spT (.lf 45671654 45671654) (.lf 47848981 52817475)) (.spT (.lf 45699067 45699067) (.lf 47895732 52817475)))) (.spC (.spC (.spT (.lf 45727799 45727799) (.lf 47965892 52840884)) (.spT (.lf 45757833 45757833) (.lf 48036223 52864328))) (.spC (.spT (.lf 45789156 45789156) (.lf 48106554 52887749)) (.spT (.lf 45821755 45821755) (.lf 48177092 52911261))))) (.spC (.spC (.spC (.spT (.lf 45855617 45855617) (.lf 48247761 52934867)) (.spT (.lf 45890729 45890729) (.lf 48318471 52958437))) (.spC (.spT (.lf 45927079 45927079) (.lf 48389319 52982042)) (.spT (.lf 45964656 45964656) (.lf 48460237 53005681)))) (.spC (.spC (.spT (.lf 46003448 46003448) (.lf 48531305 53053029)) (.spT (.lf 46043445 46043445) (.lf 48602465 53076749))) (.spC (.spT (.lf 46084635 46084635) (.lf 48673626 53100469)) (.spT (.lf 46127010 46127010) (.lf 48768784 53148048))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B4_sub_94_p0 c4_B4_sub_94_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B4_sub_94_p2 c4_B4_sub_94_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B4_sub_94_p4 c4_B4_sub_94_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B4_sub_94_p6 c4_B4_sub_94_p7)))

private theorem c4_B4_sub_95_p0 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 75279316 75279316) (.lf 79591711 89627108)) (.spT (.lf 75413459 75413459) (.lf 79864152 89704949))) (.spC (.spT (.lf 75556515 75556515) (.lf 80098741 89822091)) (.spT (.lf 75708252 75708252) (.lf 80373052 89939652)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_95_p1 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 75868456 75868456) (.lf 80648680 90057756)) (.spT (.lf 76036926 76036926) (.lf 80964330 90176125))) (.spC (.spT (.lf 76213479 76213479) (.lf 81241336 90334376)) (.spT (.lf 76397944 76397944) (.lf 81559150 90493283)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_95_p2 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 76590162 76590162) (.lf 81873298 90650467)) (.spT (.lf 76789987 76789987) (.lf 82193585 90810611))) (.spC (.spT (.lf 76997286 76997286) (.lf 82515442 91011575)) (.spT (.lf 77211933 77211933) (.lf 82878590 91172974)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_95_p3 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 77433815 77433815) (.lf 83203869 91376359)) (.spT (.lf 77662828 77662828) (.lf 83529520 91579891))) (.spC (.spT (.lf 77898876 77898876) (.lf 83855889 91743036)) (.spT (.lf 78141874 78141874) (.lf 84266545 91989429)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_95 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 75279316 75279316) (.lf 79591711 89627108)) (.spT (.lf 75413459 75413459) (.lf 79864152 89704949))) (.spC (.spT (.lf 75556515 75556515) (.lf 80098741 89822091)) (.spT (.lf 75708252 75708252) (.lf 80373052 89939652)))) (.spC (.spC (.spT (.lf 75868456 75868456) (.lf 80648680 90057756)) (.spT (.lf 76036926 76036926) (.lf 80964330 90176125))) (.spC (.spT (.lf 76213479 76213479) (.lf 81241336 90334376)) (.spT (.lf 76397944 76397944) (.lf 81559150 90493283))))) (.spC (.spC (.spC (.spT (.lf 76590162 76590162) (.lf 81873298 90650467)) (.spT (.lf 76789987 76789987) (.lf 82193585 90810611))) (.spC (.spT (.lf 76997286 76997286) (.lf 82515442 91011575)) (.spT (.lf 77211933 77211933) (.lf 82878590 91172974)))) (.spC (.spC (.spT (.lf 77433815 77433815) (.lf 83203869 91376359)) (.spT (.lf 77662828 77662828) (.lf 83529520 91579891))) (.spC (.spT (.lf 77898876 77898876) (.lf 83855889 91743036)) (.spT (.lf 78141874 78141874) (.lf 84266545 91989429)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B4_sub_95_p0 c4_B4_sub_95_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B4_sub_95_p2 c4_B4_sub_95_p3))

private theorem c4_B4_sub_96_p0 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 123311580 139146899) (.lf 144806259 163469826)) (.spT (.lf 124217839 138965925) (.lf 145870490 164037415))) (.spC (.spT (.lf 124984637 139698265) (.lf 147447313 165040772)) (.spT (.lf 126606941 140137580) (.lf 148676041 165691275)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_96_p1 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 127906773 141992975) (.lf 150202450 166635564)) (.spT (.lf 129160761 142634925) (.lf 151675023 167519108))) (.spC (.spT (.lf 130301717 143307365) (.lf 153014861 168411366)) (.spT (.lf 131708311 144087502) (.lf 154666640 169462498)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_96 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 123311580 139146899) (.lf 144806259 163469826)) (.spT (.lf 124217839 138965925) (.lf 145870490 164037415))) (.spC (.spT (.lf 124984637 139698265) (.lf 147447313 165040772)) (.spT (.lf 126606941 140137580) (.lf 148676041 165691275)))) (.spC (.spC (.spT (.lf 127906773 141992975) (.lf 150202450 166635564)) (.spT (.lf 129160761 142634925) (.lf 151675023 167519108))) (.spC (.spT (.lf 130301717 143307365) (.lf 153014861 168411366)) (.spT (.lf 131708311 144087502) (.lf 154666640 169462498))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B4_sub_96_p0 c4_B4_sub_96_p1)

private theorem c4_B4_sub_97_p0 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 232037561 262624751) (.lf 232037561 262624751)) (.lf 317977399 361455564)) (.spT (.spC (.lf 236614239 264904615) (.lf 236614239 264904615)) (.lf 357621584 357621584))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_97_p1 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 241267499 267782985) (.lf 241267499 267782985)) (.lf 363743571 363743571)) (.spT (.spC (.lf 246989258 271663715) (.lf 246989258 271663715)) (.lf 370303892 370303892))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_97 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 232037561 262624751) (.lf 232037561 262624751)) (.lf 317977399 361455564)) (.spT (.spC (.lf 236614239 264904615) (.lf 236614239 264904615)) (.lf 357621584 357621584))) (.spC (.spT (.spC (.lf 241267499 267782985) (.lf 241267499 267782985)) (.lf 363743571 363743571)) (.spT (.spC (.lf 246989258 271663715) (.lf 246989258 271663715)) (.lf 370303892 370303892)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B4_sub_97_p0 c4_B4_sub_97_p1)

private theorem c4_B4_sub_98_p0 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 402578038 459738317) (.lf 444224042 508325322)) (.lf 448604950 510953866)) (.lf 617614256 709174658)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_98_p1 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 420123082 471018522) (.lf 463584090 520817594)) (.spT (.lf 429680778 476763707) (.lf 474130514 527695696))) (.lf 643450709 724935892)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_98 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 402578038 459738317) (.lf 444224042 508325322)) (.lf 448604950 510953866)) (.lf 617614256 709174658)) (.spT (.spC (.spT (.lf 420123082 471018522) (.lf 463584090 520817594)) (.spT (.lf 429680778 476763707) (.lf 474130514 527695696))) (.lf 643450709 724935892))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B4_sub_98_p0 c4_B4_sub_98_p1)

theorem c4_B4_sub_99 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 780213897 904898776) (.lf 860925680 1002425513)) (.spT (.lf 814406538 924674771) (.lf 898655490 1024720402))) (.spC (.lf 1192398266 1395986333) (.lf 1192398266 1395986333))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_100 :
    evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1484322861 1763528452) (.lf 1763426305 2118751017)) (.spT (.lf 2016522383 2454511307) (.spC (.lf 2245672654 2771155317) (.lf 2291809998 2787932533)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 45423386 45423386) (.lf 46947826 52794497)) (.spT (.lf 45423943 45423943) (.lf 46993696 52794497))) (.spC (.spT (.lf 45426183 45426183) (.lf 47016631 52771551)) (.spT (.lf 45430080 45430080) (.lf 47062568 52771551)))) (.spC (.spC (.spT (.lf 45435608 45435608) (.lf 47108550 52748605)) (.spT (.lf 45442742 45442742) (.lf 47154577 52748605))) (.spC (.spT (.lf 45451458 45451458) (.lf 47200649 52748605)) (.spT (.lf 45461732 45461732) (.lf 47246766 52748605))))) (.spC (.spC (.spC (.spT (.lf 45473542 45473542) (.lf 47292930 52748402)) (.spT (.lf 45486866 45486866) (.lf 47339137 52725299))) (.spC (.spT (.lf 45501682 45501682) (.lf 47385389 52725276)) (.spT (.lf 45517972 45517972) (.lf 47431686 52748425)))) (.spC (.spC (.spT (.lf 45535714 45535714) (.lf 47501076 52748470)) (.spT (.lf 45554890 45554890) (.lf 47547487 52748470))) (.spC (.spT (.lf 45575481 45575481) (.lf 47617216 52771709)) (.spT (.lf 45597470 45597470) (.lf 47663740 52771709)))))) (.spC (.spC (.spC (.spC (.spT (.lf 45620839 45620839) (.lf 47732333 52794134)) (.spT (.lf 45645573 45645573) (.lf 47778970 52794134))) (.spC (.spT (.lf 45671654 45671654) (.lf 47848981 52817475)) (.spT (.lf 45699067 45699067) (.lf 47895732 52817475)))) (.spC (.spC (.spT (.lf 45727799 45727799) (.lf 47965892 52840884)) (.spT (.lf 45757833 45757833) (.lf 48036223 52864328))) (.spC (.spT (.lf 45789156 45789156) (.lf 48106554 52887749)) (.spT (.lf 45821755 45821755) (.lf 48177092 52911261))))) (.spC (.spC (.spC (.spT (.lf 45855617 45855617) (.lf 48247761 52934867)) (.spT (.lf 45890729 45890729) (.lf 48318471 52958437))) (.spC (.spT (.lf 45927079 45927079) (.lf 48389319 52982042)) (.spT (.lf 45964656 45964656) (.lf 48460237 53005681)))) (.spC (.spC (.spT (.lf 46003448 46003448) (.lf 48531305 53053029)) (.spT (.lf 46043445 46043445) (.lf 48602465 53076749))) (.spC (.spT (.lf 46084635 46084635) (.lf 48673626 53100469)) (.spT (.lf 46127010 46127010) (.lf 48768784 53148048))))))) = true) ∧
    (evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 75279316 75279316) (.lf 79591711 89627108)) (.spT (.lf 75413459 75413459) (.lf 79864152 89704949))) (.spC (.spT (.lf 75556515 75556515) (.lf 80098741 89822091)) (.spT (.lf 75708252 75708252) (.lf 80373052 89939652)))) (.spC (.spC (.spT (.lf 75868456 75868456) (.lf 80648680 90057756)) (.spT (.lf 76036926 76036926) (.lf 80964330 90176125))) (.spC (.spT (.lf 76213479 76213479) (.lf 81241336 90334376)) (.spT (.lf 76397944 76397944) (.lf 81559150 90493283))))) (.spC (.spC (.spC (.spT (.lf 76590162 76590162) (.lf 81873298 90650467)) (.spT (.lf 76789987 76789987) (.lf 82193585 90810611))) (.spC (.spT (.lf 76997286 76997286) (.lf 82515442 91011575)) (.spT (.lf 77211933 77211933) (.lf 82878590 91172974)))) (.spC (.spC (.spT (.lf 77433815 77433815) (.lf 83203869 91376359)) (.spT (.lf 77662828 77662828) (.lf 83529520 91579891))) (.spC (.spT (.lf 77898876 77898876) (.lf 83855889 91743036)) (.spT (.lf 78141874 78141874) (.lf 84266545 91989429)))))) = true) ∧
    (evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 123311580 139146899) (.lf 144806259 163469826)) (.spT (.lf 124217839 138965925) (.lf 145870490 164037415))) (.spC (.spT (.lf 124984637 139698265) (.lf 147447313 165040772)) (.spT (.lf 126606941 140137580) (.lf 148676041 165691275)))) (.spC (.spC (.spT (.lf 127906773 141992975) (.lf 150202450 166635564)) (.spT (.lf 129160761 142634925) (.lf 151675023 167519108))) (.spC (.spT (.lf 130301717 143307365) (.lf 153014861 168411366)) (.spT (.lf 131708311 144087502) (.lf 154666640 169462498))))) = true) ∧
    (evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 232037561 262624751) (.lf 232037561 262624751)) (.lf 317977399 361455564)) (.spT (.spC (.lf 236614239 264904615) (.lf 236614239 264904615)) (.lf 357621584 357621584))) (.spC (.spT (.spC (.lf 241267499 267782985) (.lf 241267499 267782985)) (.lf 363743571 363743571)) (.spT (.spC (.lf 246989258 271663715) (.lf 246989258 271663715)) (.lf 370303892 370303892)))) = true) ∧
    (evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 402578038 459738317) (.lf 444224042 508325322)) (.lf 448604950 510953866)) (.lf 617614256 709174658)) (.spT (.spC (.spT (.lf 420123082 471018522) (.lf 463584090 520817594)) (.spT (.lf 429680778 476763707) (.lf 474130514 527695696))) (.lf 643450709 724935892))) = true) ∧
    (evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 780213897 904898776) (.lf 860925680 1002425513)) (.spT (.lf 814406538 924674771) (.lf 898655490 1024720402))) (.spC (.lf 1192398266 1395986333) (.lf 1192398266 1395986333))) = true) ∧
    (evalC4Tree fn4_B4_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1484322861 1763528452) (.lf 1763426305 2118751017)) (.spT (.lf 2016522383 2454511307) (.spC (.lf 2245672654 2771155317) (.lf 2291809998 2787932533)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B4_sub_94, c4_B4_sub_95, c4_B4_sub_96, c4_B4_sub_97, c4_B4_sub_98, c4_B4_sub_99, c4_B4_sub_100, c4_B4_bot_s2_0⟩
