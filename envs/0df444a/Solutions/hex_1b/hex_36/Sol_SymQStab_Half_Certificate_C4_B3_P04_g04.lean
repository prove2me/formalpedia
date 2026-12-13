-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P04_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:13:15.671098+00:00
-- url     : https://prove2.me/submissions/d6ee3982-e6a1-47a0-bb1a-c30600326313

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_100_p0 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43466366 43466366) (.lf 46160240 50479479)) (.spT (.lf 43466899 43466899) (.lf 46205340 50479479))) (.spC (.spT (.lf 43469043 43469043) (.lf 46227890 50479479)) (.spT (.lf 43472772 43472772) (.lf 46273057 50479479)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_100_p1 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43478062 43478062) (.lf 46295695 50479479)) (.spT (.lf 43484888 43484888) (.lf 46340928 50479479))) (.spC (.spT (.lf 43493229 43493229) (.lf 46386227 50479479)) (.spT (.lf 43503060 43503060) (.lf 46408877 50479479)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_100_p2 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43514361 43514361) (.lf 46454011 50479435)) (.spT (.lf 43527111 43527111) (.lf 46499398 50479435))) (.spC (.spT (.lf 43541289 43541289) (.lf 46544830 50502150)) (.spT (.lf 43556877 43556877) (.lf 46590306 50502150)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_100_p3 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43573854 43573854) (.lf 46635827 50524911)) (.spT (.lf 43592204 43592204) (.lf 46681392 50524911))) (.spC (.spT (.lf 43611908 43611908) (.lf 46726957 50547716)) (.spT (.lf 43632950 43632950) (.lf 46795471 50570554)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_100_p4 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43655312 43655312) (.lf 46840173 50569792)) (.spT (.lf 43678980 43678980) (.lf 46885938 50592674))) (.spC (.spT (.lf 43703938 43703938) (.lf 46954641 50615545)) (.spT (.lf 43730170 43730170) (.lf 47000517 50638484)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_100_p5 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43757664 43757664) (.lf 47069332 50661366)) (.spT (.lf 43786404 43786404) (.lf 47115321 50684360))) (.spC (.spT (.lf 43816378 43816378) (.lf 47184360 50707343)) (.spT (.lf 43847572 43847572) (.lf 47230461 50730394)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_100_p6 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43879975 43879975) (.lf 47299977 50776406)) (.spT (.lf 43913574 43913574) (.lf 47369298 50799513))) (.spC (.spT (.lf 43948358 43948358) (.lf 47415512 50822620)) (.spT (.lf 43984316 43984316) (.lf 47485036 50868970)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_100_p7 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 44021437 44021437) (.lf 47554697 50892213)) (.spT (.lf 44059710 44059710) (.lf 47624425 50938698))) (.spC (.spT (.lf 44099126 44099126) (.lf 47694154 50961941)) (.spT (.lf 44139675 44139675) (.lf 47764087 51008563)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_100 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43466366 43466366) (.lf 46160240 50479479)) (.spT (.lf 43466899 43466899) (.lf 46205340 50479479))) (.spC (.spT (.lf 43469043 43469043) (.lf 46227890 50479479)) (.spT (.lf 43472772 43472772) (.lf 46273057 50479479)))) (.spC (.spC (.spT (.lf 43478062 43478062) (.lf 46295695 50479479)) (.spT (.lf 43484888 43484888) (.lf 46340928 50479479))) (.spC (.spT (.lf 43493229 43493229) (.lf 46386227 50479479)) (.spT (.lf 43503060 43503060) (.lf 46408877 50479479))))) (.spC (.spC (.spC (.spT (.lf 43514361 43514361) (.lf 46454011 50479435)) (.spT (.lf 43527111 43527111) (.lf 46499398 50479435))) (.spC (.spT (.lf 43541289 43541289) (.lf 46544830 50502150)) (.spT (.lf 43556877 43556877) (.lf 46590306 50502150)))) (.spC (.spC (.spT (.lf 43573854 43573854) (.lf 46635827 50524911)) (.spT (.lf 43592204 43592204) (.lf 46681392 50524911))) (.spC (.spT (.lf 43611908 43611908) (.lf 46726957 50547716)) (.spT (.lf 43632950 43632950) (.lf 46795471 50570554)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43655312 43655312) (.lf 46840173 50569792)) (.spT (.lf 43678980 43678980) (.lf 46885938 50592674))) (.spC (.spT (.lf 43703938 43703938) (.lf 46954641 50615545)) (.spT (.lf 43730170 43730170) (.lf 47000517 50638484)))) (.spC (.spC (.spT (.lf 43757664 43757664) (.lf 47069332 50661366)) (.spT (.lf 43786404 43786404) (.lf 47115321 50684360))) (.spC (.spT (.lf 43816378 43816378) (.lf 47184360 50707343)) (.spT (.lf 43847572 43847572) (.lf 47230461 50730394))))) (.spC (.spC (.spC (.spT (.lf 43879975 43879975) (.lf 47299977 50776406)) (.spT (.lf 43913574 43913574) (.lf 47369298 50799513))) (.spC (.spT (.lf 43948358 43948358) (.lf 47415512 50822620)) (.spT (.lf 43984316 43984316) (.lf 47485036 50868970)))) (.spC (.spC (.spT (.lf 44021437 44021437) (.lf 47554697 50892213)) (.spT (.lf 44059710 44059710) (.lf 47624425 50938698))) (.spC (.spT (.lf 44099126 44099126) (.lf 47694154 50961941)) (.spT (.lf 44139675 44139675) (.lf 47764087 51008563))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B3_sub_100_p0 c4_B3_sub_100_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B3_sub_100_p2 c4_B3_sub_100_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B3_sub_100_p4 c4_B3_sub_100_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B3_sub_100_p6 c4_B3_sub_100_p7)))

private theorem c4_B3_sub_101_p0 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 72035985 72035985) (.lf 78219241 85715520)) (.spT (.lf 72164348 72164348) (.lf 78487115 85830323))) (.spC (.spT (.lf 72301241 72301241) (.lf 78678904 85945351)) (.spT (.lf 72446440 72446440) (.lf 78986845 86099322)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_101_p1 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 72599742 72599742) (.lf 79218112 86214768)) (.spT (.lf 72760954 72760954) (.lf 79450650 86369793))) (.spC (.spT (.lf 72929900 72929900) (.lf 79722439 86525123)) (.spT (.lf 73106417 73106417) (.lf 80034464 86720138)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_101_p2 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 73290354 73290354) (.lf 80305617 86873999)) (.spT (.lf 73481570 73481570) (.lf 80619925 87070441))) (.spC (.spT (.lf 73679937 73679937) (.lf 80896100 87228269)) (.spT (.lf 73885336 73885336) (.lf 81212718 87465733)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_101_p3 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 74097659 74097659) (.lf 81570273 87664096)) (.spT (.lf 74316805 74316805) (.lf 81849623 87863632))) (.spC (.spT (.lf 74542684 74542684) (.lf 82210039 88104014)) (.spT (.lf 74775212 74775212) (.lf 82531801 88345335)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_101 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 72035985 72035985) (.lf 78219241 85715520)) (.spT (.lf 72164348 72164348) (.lf 78487115 85830323))) (.spC (.spT (.lf 72301241 72301241) (.lf 78678904 85945351)) (.spT (.lf 72446440 72446440) (.lf 78986845 86099322)))) (.spC (.spC (.spT (.lf 72599742 72599742) (.lf 79218112 86214768)) (.spT (.lf 72760954 72760954) (.lf 79450650 86369793))) (.spC (.spT (.lf 72929900 72929900) (.lf 79722439 86525123)) (.spT (.lf 73106417 73106417) (.lf 80034464 86720138))))) (.spC (.spC (.spC (.spT (.lf 73290354 73290354) (.lf 80305617 86873999)) (.spT (.lf 73481570 73481570) (.lf 80619925 87070441))) (.spC (.spT (.lf 73679937 73679937) (.lf 80896100 87228269)) (.spT (.lf 73885336 73885336) (.lf 81212718 87465733)))) (.spC (.spC (.spT (.lf 74097659 74097659) (.lf 81570273 87664096)) (.spT (.lf 74316805 74316805) (.lf 81849623 87863632))) (.spC (.spT (.lf 74542684 74542684) (.lf 82210039 88104014)) (.spT (.lf 74775212 74775212) (.lf 82531801 88345335)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B3_sub_101_p0 c4_B3_sub_101_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B3_sub_101_p2 c4_B3_sub_101_p3))

private theorem c4_B3_sub_102_p0 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 121132702 133122189) (.lf 142247577 156459682)) (.spT (.lf 122142141 133694732) (.lf 143432973 157226704))) (.spC (.spT (.lf 123037031 134152081) (.lf 144483853 157856463)) (.spT (.lf 124245646 134912732) (.lf 145903144 158849967)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_102_p1 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 125337833 135552791) (.lf 147185712 159700447)) (.spT (.lf 126506341 136338755) (.lf 148557905 160711536))) (.spC (.spT (.lf 127561067 137011316) (.lf 149796482 161587301)) (.spT (.lf 128939428 137922942) (.lf 151415108 162764484)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_102 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 121132702 133122189) (.lf 142247577 156459682)) (.spT (.lf 122142141 133694732) (.lf 143432973 157226704))) (.spC (.spT (.lf 123037031 134152081) (.lf 144483853 157856463)) (.spT (.lf 124245646 134912732) (.lf 145903144 158849967)))) (.spC (.spC (.spT (.lf 125337833 135552791) (.lf 147185712 159700447)) (.spT (.lf 126506341 136338755) (.lf 148557905 160711536))) (.spC (.spT (.lf 127561067 137011316) (.lf 149796482 161587301)) (.spT (.lf 128939428 137922942) (.lf 151415108 162764484))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B3_sub_102_p0 c4_B3_sub_102_p1)

private theorem c4_B3_sub_103_p0 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 227625143 250492533) (.lf 227625143 250492533)) (.lf 336791719 336791719)) (.spT (.spC (.lf 231886106 254921692) (.lf 231886106 254921692)) (.lf 342213827 342213827))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_103_p1 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 236693873 257162720) (.lf 236693873 257162720)) (.lf 348072054 348072054)) (.spT (.spC (.lf 241590988 261406670) (.lf 241590988 261406670)) (.lf 354349731 354349731))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_103 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 227625143 250492533) (.lf 227625143 250492533)) (.lf 336791719 336791719)) (.spT (.spC (.lf 231886106 254921692) (.lf 231886106 254921692)) (.lf 342213827 342213827))) (.spC (.spT (.spC (.lf 236693873 257162720) (.lf 236693873 257162720)) (.lf 348072054 348072054)) (.spT (.spC (.lf 241590988 261406670) (.lf 241590988 261406670)) (.lf 354349731 354349731)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B3_sub_103_p0 c4_B3_sub_103_p1)

private theorem c4_B3_sub_104_p0 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 394497266 440918264) (.lf 435307328 488530003)) (.spT (.lf 402496468 446633001) (.lf 444134034 494342712))) (.lf 602161582 681377990)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_104_p1 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 411000139 452809926) (.lf 453517395 500641838)) (.spT (.lf 419943763 458946401) (.lf 463386221 507819166))) (.lf 629478223 699879139)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_104 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 394497266 440918264) (.lf 435307328 488530003)) (.spT (.lf 402496468 446633001) (.lf 444134034 494342712))) (.lf 602161582 681377990)) (.spT (.spC (.spT (.lf 411000139 452809926) (.lf 453517395 500641838)) (.spT (.lf 419943763 458946401) (.lf 463386221 507819166))) (.lf 629478223 699879139))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B3_sub_104_p0 c4_B3_sub_104_p1)

theorem c4_B3_sub_105 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 762388433 871124871) (.lf 839447049 964578937)) (.spT (.lf 795866568 892190243) (.lf 876308995 988036539))) (.spC (.lf 1162286353 1349899780) (.lf 1162286353 1349899780))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_106 :
    evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1444682900 1716703392) (.lf 1710158818 2062439471)) (.spT (.lf 1949752021 2396777657) (.spC (.lf 2171773473 2711644443) (.lf 2171773473 2711644443)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43466366 43466366) (.lf 46160240 50479479)) (.spT (.lf 43466899 43466899) (.lf 46205340 50479479))) (.spC (.spT (.lf 43469043 43469043) (.lf 46227890 50479479)) (.spT (.lf 43472772 43472772) (.lf 46273057 50479479)))) (.spC (.spC (.spT (.lf 43478062 43478062) (.lf 46295695 50479479)) (.spT (.lf 43484888 43484888) (.lf 46340928 50479479))) (.spC (.spT (.lf 43493229 43493229) (.lf 46386227 50479479)) (.spT (.lf 43503060 43503060) (.lf 46408877 50479479))))) (.spC (.spC (.spC (.spT (.lf 43514361 43514361) (.lf 46454011 50479435)) (.spT (.lf 43527111 43527111) (.lf 46499398 50479435))) (.spC (.spT (.lf 43541289 43541289) (.lf 46544830 50502150)) (.spT (.lf 43556877 43556877) (.lf 46590306 50502150)))) (.spC (.spC (.spT (.lf 43573854 43573854) (.lf 46635827 50524911)) (.spT (.lf 43592204 43592204) (.lf 46681392 50524911))) (.spC (.spT (.lf 43611908 43611908) (.lf 46726957 50547716)) (.spT (.lf 43632950 43632950) (.lf 46795471 50570554)))))) (.spC (.spC (.spC (.spC (.spT (.lf 43655312 43655312) (.lf 46840173 50569792)) (.spT (.lf 43678980 43678980) (.lf 46885938 50592674))) (.spC (.spT (.lf 43703938 43703938) (.lf 46954641 50615545)) (.spT (.lf 43730170 43730170) (.lf 47000517 50638484)))) (.spC (.spC (.spT (.lf 43757664 43757664) (.lf 47069332 50661366)) (.spT (.lf 43786404 43786404) (.lf 47115321 50684360))) (.spC (.spT (.lf 43816378 43816378) (.lf 47184360 50707343)) (.spT (.lf 43847572 43847572) (.lf 47230461 50730394))))) (.spC (.spC (.spC (.spT (.lf 43879975 43879975) (.lf 47299977 50776406)) (.spT (.lf 43913574 43913574) (.lf 47369298 50799513))) (.spC (.spT (.lf 43948358 43948358) (.lf 47415512 50822620)) (.spT (.lf 43984316 43984316) (.lf 47485036 50868970)))) (.spC (.spC (.spT (.lf 44021437 44021437) (.lf 47554697 50892213)) (.spT (.lf 44059710 44059710) (.lf 47624425 50938698))) (.spC (.spT (.lf 44099126 44099126) (.lf 47694154 50961941)) (.spT (.lf 44139675 44139675) (.lf 47764087 51008563))))))) = true) ∧
    (evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 72035985 72035985) (.lf 78219241 85715520)) (.spT (.lf 72164348 72164348) (.lf 78487115 85830323))) (.spC (.spT (.lf 72301241 72301241) (.lf 78678904 85945351)) (.spT (.lf 72446440 72446440) (.lf 78986845 86099322)))) (.spC (.spC (.spT (.lf 72599742 72599742) (.lf 79218112 86214768)) (.spT (.lf 72760954 72760954) (.lf 79450650 86369793))) (.spC (.spT (.lf 72929900 72929900) (.lf 79722439 86525123)) (.spT (.lf 73106417 73106417) (.lf 80034464 86720138))))) (.spC (.spC (.spC (.spT (.lf 73290354 73290354) (.lf 80305617 86873999)) (.spT (.lf 73481570 73481570) (.lf 80619925 87070441))) (.spC (.spT (.lf 73679937 73679937) (.lf 80896100 87228269)) (.spT (.lf 73885336 73885336) (.lf 81212718 87465733)))) (.spC (.spC (.spT (.lf 74097659 74097659) (.lf 81570273 87664096)) (.spT (.lf 74316805 74316805) (.lf 81849623 87863632))) (.spC (.spT (.lf 74542684 74542684) (.lf 82210039 88104014)) (.spT (.lf 74775212 74775212) (.lf 82531801 88345335)))))) = true) ∧
    (evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 121132702 133122189) (.lf 142247577 156459682)) (.spT (.lf 122142141 133694732) (.lf 143432973 157226704))) (.spC (.spT (.lf 123037031 134152081) (.lf 144483853 157856463)) (.spT (.lf 124245646 134912732) (.lf 145903144 158849967)))) (.spC (.spC (.spT (.lf 125337833 135552791) (.lf 147185712 159700447)) (.spT (.lf 126506341 136338755) (.lf 148557905 160711536))) (.spC (.spT (.lf 127561067 137011316) (.lf 149796482 161587301)) (.spT (.lf 128939428 137922942) (.lf 151415108 162764484))))) = true) ∧
    (evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 227625143 250492533) (.lf 227625143 250492533)) (.lf 336791719 336791719)) (.spT (.spC (.lf 231886106 254921692) (.lf 231886106 254921692)) (.lf 342213827 342213827))) (.spC (.spT (.spC (.lf 236693873 257162720) (.lf 236693873 257162720)) (.lf 348072054 348072054)) (.spT (.spC (.lf 241590988 261406670) (.lf 241590988 261406670)) (.lf 354349731 354349731)))) = true) ∧
    (evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 394497266 440918264) (.lf 435307328 488530003)) (.spT (.lf 402496468 446633001) (.lf 444134034 494342712))) (.lf 602161582 681377990)) (.spT (.spC (.spT (.lf 411000139 452809926) (.lf 453517395 500641838)) (.spT (.lf 419943763 458946401) (.lf 463386221 507819166))) (.lf 629478223 699879139))) = true) ∧
    (evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 762388433 871124871) (.lf 839447049 964578937)) (.spT (.lf 795866568 892190243) (.lf 876308995 988036539))) (.spC (.lf 1162286353 1349899780) (.lf 1162286353 1349899780))) = true) ∧
    (evalC4Tree fn4_B3_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1444682900 1716703392) (.lf 1710158818 2062439471)) (.spT (.lf 1949752021 2396777657) (.spC (.lf 2171773473 2711644443) (.lf 2171773473 2711644443)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B3_sub_100, c4_B3_sub_101, c4_B3_sub_102, c4_B3_sub_103, c4_B3_sub_104, c4_B3_sub_105, c4_B3_sub_106, c4_B3_bot_s2_0⟩
