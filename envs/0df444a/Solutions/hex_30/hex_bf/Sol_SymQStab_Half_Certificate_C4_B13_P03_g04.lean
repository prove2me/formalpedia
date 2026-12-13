-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P03_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:03.620227+00:00
-- url     : https://prove2.me/submissions/2d437b7e-7a12-413c-a6b5-1e167c2cedb4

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_103_p0 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39305236 44630065) (.lf 44424461 50443422)) (.spT (.lf 39286053 44502816) (.lf 44402780 50313336))) (.spC (.spT (.lf 39247688 44356681) (.lf 44359418 50161526)) (.spT (.lf 39247688 44248381) (.lf 44359418 50053227)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_103_p1 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39209472 44102879) (.lf 44316225 49902072)) (.spT (.lf 39209472 43994685) (.lf 44316225 49793878))) (.spC (.spT (.lf 39190308 43954136) (.lf 44294565 49663982)) (.spT (.lf 39171182 43827217) (.lf 44272947 49534276)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_103_p2 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39152149 43723629) (.lf 44251435 49427915)) (.spT (.lf 39133041 43596833) (.lf 44229838 49298336))) (.spC (.spT (.lf 39133041 43488639) (.lf 44229838 49190141)) (.spT (.lf 39046654 43380656) (.lf 44229838 49082158)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_103_p3 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39008634 43257049) (.lf 44186771 48953000)) (.spT (.lf 39008634 43149171) (.lf 44186771 48845122))) (.spC (.spT (.lf 38989587 43044043) (.lf 44165196 48737213)) (.spT (.lf 38989587 42936218) (.lf 44165196 48629387)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_103_p4 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38989494 42913517) (.lf 44165091 48520413)) (.spT (.lf 38989494 42805692) (.lf 44165091 48412588))) (.spC (.spT (.lf 38970465 42700688) (.lf 44143536 48304848)) (.spT (.lf 38970465 42614470) (.lf 44143536 48218630)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_103_p5 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39056683 42506698) (.lf 44143536 48110857)) (.spT (.lf 39056683 42485143) (.lf 44143536 48003085))) (.spC (.spT (.lf 38970465 42312707) (.lf 44143536 47916867)) (.spT (.lf 39056683 42291153) (.lf 44143536 47809095)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_103_p6 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39056683 42205692) (.lf 44143536 47723634)) (.spT (.lf 39056683 42119474) (.lf 44143536 47637416))) (.spC (.spT (.lf 39056683 42011702) (.lf 44143536 47529644)) (.spT (.lf 39056683 41925484) (.lf 44143536 47443426)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_103_p7 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39056674 41839310) (.lf 44143526 47357250)) (.spT (.lf 39032615 41793528) (.lf 44165080 47271033))) (.spC (.spT (.lf 39075754 41750375) (.lf 44165091 47184752)) (.spT (.lf 39075754 41664115) (.lf 44165091 47098492)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_103 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39305236 44630065) (.lf 44424461 50443422)) (.spT (.lf 39286053 44502816) (.lf 44402780 50313336))) (.spC (.spT (.lf 39247688 44356681) (.lf 44359418 50161526)) (.spT (.lf 39247688 44248381) (.lf 44359418 50053227)))) (.spC (.spC (.spT (.lf 39209472 44102879) (.lf 44316225 49902072)) (.spT (.lf 39209472 43994685) (.lf 44316225 49793878))) (.spC (.spT (.lf 39190308 43954136) (.lf 44294565 49663982)) (.spT (.lf 39171182 43827217) (.lf 44272947 49534276))))) (.spC (.spC (.spC (.spT (.lf 39152149 43723629) (.lf 44251435 49427915)) (.spT (.lf 39133041 43596833) (.lf 44229838 49298336))) (.spC (.spT (.lf 39133041 43488639) (.lf 44229838 49190141)) (.spT (.lf 39046654 43380656) (.lf 44229838 49082158)))) (.spC (.spC (.spT (.lf 39008634 43257049) (.lf 44186771 48953000)) (.spT (.lf 39008634 43149171) (.lf 44186771 48845122))) (.spC (.spT (.lf 38989587 43044043) (.lf 44165196 48737213)) (.spT (.lf 38989587 42936218) (.lf 44165196 48629387)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38989494 42913517) (.lf 44165091 48520413)) (.spT (.lf 38989494 42805692) (.lf 44165091 48412588))) (.spC (.spT (.lf 38970465 42700688) (.lf 44143536 48304848)) (.spT (.lf 38970465 42614470) (.lf 44143536 48218630)))) (.spC (.spC (.spT (.lf 39056683 42506698) (.lf 44143536 48110857)) (.spT (.lf 39056683 42485143) (.lf 44143536 48003085))) (.spC (.spT (.lf 38970465 42312707) (.lf 44143536 47916867)) (.spT (.lf 39056683 42291153) (.lf 44143536 47809095))))) (.spC (.spC (.spC (.spT (.lf 39056683 42205692) (.lf 44143536 47723634)) (.spT (.lf 39056683 42119474) (.lf 44143536 47637416))) (.spC (.spT (.lf 39056683 42011702) (.lf 44143536 47529644)) (.spT (.lf 39056683 41925484) (.lf 44143536 47443426)))) (.spC (.spC (.spT (.lf 39056674 41839310) (.lf 44143526 47357250)) (.spT (.lf 39032615 41793528) (.lf 44165080 47271033))) (.spC (.spT (.lf 39075754 41750375) (.lf 44165091 47184752)) (.spT (.lf 39075754 41664115) (.lf 44165091 47098492))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B13_sub_103_p0 c4_B13_sub_103_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B13_sub_103_p2 c4_B13_sub_103_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B13_sub_103_p4 c4_B13_sub_103_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B13_sub_103_p6 c4_B13_sub_103_p7)))

private theorem c4_B13_sub_104_p0 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39093922 41578273) (.lf 44185625 47015177)) (.spT (.lf 39093922 41491973) (.lf 44185625 46928876))) (.spC (.spT (.lf 39113011 41403040) (.lf 44207200 46842598)) (.spT (.lf 39045725 41335627) (.lf 44228786 46777841)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_104_p1 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39132100 41249349) (.lf 44228775 46691562)) (.spT (.lf 39151207 41181904) (.lf 44250371 46626774))) (.spC (.spT (.lf 39151179 41181918) (.lf 44250340 46540358)) (.spT (.lf 39189450 41111797) (.lf 44293595 46475474)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_104_p2 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39189432 41025436) (.lf 44293574 46389111)) (.spT (.lf 39208577 40957901) (.lf 44315212 46324196))) (.spC (.spT (.lf 39227703 40890389) (.lf 44336830 46259302)) (.spT (.lf 39246866 40822788) (.lf 44358489 46194324)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_104_p3 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39179275 40733633) (.lf 44380064 46107781)) (.spT (.lf 39285128 40752721) (.lf 44401734 46042771))) (.spC (.spT (.lf 39304357 40684963) (.lf 44423467 45977603)) (.spT (.lf 39323558 40617272) (.lf 44445169 45912497)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_104_p4 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39342368 40550349) (.lf 44466429 45848107)) (.spT (.lf 39380807 40501727) (.lf 44509874 45804662))) (.spC (.spT (.lf 39400026 40433929) (.lf 44531597 45739451)) (.spT (.lf 39351480 40363447) (.lf 44575128 45674155)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_104_p5 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39414302 40338953) (.lf 44596957 45608711)) (.spT (.lf 39409218 40246637) (.lf 44640530 45565138))) (.spC (.spT (.lf 39515710 40265835) (.lf 44662348 45499704)) (.spT (.lf 39554319 40217084) (.lf 44705985 45456067)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_104_p6 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39573341 40149279) (.lf 44727484 45390781)) (.spT (.lf 39612005 40100457) (.lf 44771185 45347080))) (.spC (.spT (.lf 39650727 40051585) (.lf 44814949 45303337)) (.spT (.lf 39670087 39983374) (.lf 44836832 45237690)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_104_p7 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39708818 39934362) (.lf 44880607 45193808)) (.spT (.lf 39747634 39885349) (.lf 44924479 45149936))) (.spC (.spT (.lf 39742536 39880208) (.lf 44968350 45106022)) (.spT (.lf 39825342 39875099) (.lf 45012308 45062065)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_104 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39093922 41578273) (.lf 44185625 47015177)) (.spT (.lf 39093922 41491973) (.lf 44185625 46928876))) (.spC (.spT (.lf 39113011 41403040) (.lf 44207200 46842598)) (.spT (.lf 39045725 41335627) (.lf 44228786 46777841)))) (.spC (.spC (.spT (.lf 39132100 41249349) (.lf 44228775 46691562)) (.spT (.lf 39151207 41181904) (.lf 44250371 46626774))) (.spC (.spT (.lf 39151179 41181918) (.lf 44250340 46540358)) (.spT (.lf 39189450 41111797) (.lf 44293595 46475474))))) (.spC (.spC (.spC (.spT (.lf 39189432 41025436) (.lf 44293574 46389111)) (.spT (.lf 39208577 40957901) (.lf 44315212 46324196))) (.spC (.spT (.lf 39227703 40890389) (.lf 44336830 46259302)) (.spT (.lf 39246866 40822788) (.lf 44358489 46194324)))) (.spC (.spC (.spT (.lf 39179275 40733633) (.lf 44380064 46107781)) (.spT (.lf 39285128 40752721) (.lf 44401734 46042771))) (.spC (.spT (.lf 39304357 40684963) (.lf 44423467 45977603)) (.spT (.lf 39323558 40617272) (.lf 44445169 45912497)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39342368 40550349) (.lf 44466429 45848107)) (.spT (.lf 39380807 40501727) (.lf 44509874 45804662))) (.spC (.spT (.lf 39400026 40433929) (.lf 44531597 45739451)) (.spT (.lf 39351480 40363447) (.lf 44575128 45674155)))) (.spC (.spC (.spT (.lf 39414302 40338953) (.lf 44596957 45608711)) (.spT (.lf 39409218 40246637) (.lf 44640530 45565138))) (.spC (.spT (.lf 39515710 40265835) (.lf 44662348 45499704)) (.spT (.lf 39554319 40217084) (.lf 44705985 45456067))))) (.spC (.spC (.spC (.spT (.lf 39573341 40149279) (.lf 44727484 45390781)) (.spT (.lf 39612005 40100457) (.lf 44771185 45347080))) (.spC (.spT (.lf 39650727 40051585) (.lf 44814949 45303337)) (.spT (.lf 39670087 39983374) (.lf 44836832 45237690)))) (.spC (.spC (.spT (.lf 39708818 39934362) (.lf 44880607 45193808)) (.spT (.lf 39747634 39885349) (.lf 44924479 45149936))) (.spC (.spT (.lf 39742536 39880208) (.lf 44968350 45106022)) (.spT (.lf 39825342 39875099) (.lf 45012308 45062065))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B13_sub_104_p0 c4_B13_sub_104_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B13_sub_104_p2 c4_B13_sub_104_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B13_sub_104_p4 c4_B13_sub_104_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B13_sub_104_p6 c4_B13_sub_104_p7)))

private theorem c4_B13_sub_105_p0 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64971416 73680455) (.lf 75261007 85439988)) (.spT (.lf 64907967 73397807) (.lf 75187510 84999005))) (.spC (.spT (.lf 64844519 72968380) (.lf 75114013 84558238)) (.spT (.lf 64781256 72539996) (.lf 75040731 84118546)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_105_p1 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64718486 72261226) (.lf 74968020 83682135)) (.spT (.lf 64718486 71894813) (.lf 74968020 83315722))) (.spC (.spT (.lf 64655469 71540664) (.lf 74895023 82950452)) (.spT (.lf 64623899 71143967) (.lf 74858453 82548184)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_105_p2 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64592205 71073812) (.lf 74821740 82180164)) (.spT (.lf 64592205 70708472) (.lf 74821740 81814824))) (.spC (.spT (.lf 64592205 70380307) (.lf 74821740 81486659)) (.spT (.lf 64592205 70051500) (.lf 74821740 81157852)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_105_p3 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64592205 69723656) (.lf 74821740 80830008)) (.spT (.lf 64592205 69394850) (.lf 74821740 80501202))) (.spC (.spT (.lf 64592190 69102651) (.lf 74821722 80209001)) (.spT (.lf 64623745 69097226) (.lf 74858274 79916586)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_105_p4 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64653822 68805090) (.lf 74893116 79629486)) (.spT (.lf 64685407 68543695) (.lf 74929702 79373379))) (.spC (.spT (.lf 64716992 68245552) (.lf 74966289 79080524)) (.spT (.lf 64780223 68015231) (.lf 75039534 78860789)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_105_p5 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64843408 67748509) (.lf 75112726 78604645)) (.spT (.lf 64906731 67517851) (.lf 75186078 78384588))) (.spC (.spT (.lf 64970179 67544299) (.lf 75259574 78127676)) (.spT (.lf 65033626 67313476) (.lf 75333069 77907189)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_105_p6 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65096458 67046394) (.lf 75405852 77650342)) (.spT (.lf 65223724 66878242) (.lf 75553273 77502921))) (.spC (.spT (.lf 65287590 66793893) (.lf 75627254 77281267)) (.spT (.lf 65383273 66593797) (.lf 75738090 77096539)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_105_p7 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65478629 66393661) (.lf 75848547 76911721)) (.spT (.lf 65606642 66187740) (.lf 75996834 76726363))) (.spC (.spT (.lf 65702871 66172246) (.lf 76108303 76577678)) (.spT (.lf 65831322 66003108) (.lf 76257097 76428883)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_105 :
    evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 64971416 73680455) (.lf 75261007 85439988)) (.spT (.lf 64907967 73397807) (.lf 75187510 84999005))) (.spC (.spT (.lf 64844519 72968380) (.lf 75114013 84558238)) (.spT (.lf 64781256 72539996) (.lf 75040731 84118546)))) (.spC (.spC (.spT (.lf 64718486 72261226) (.lf 74968020 83682135)) (.spT (.lf 64718486 71894813) (.lf 74968020 83315722))) (.spC (.spT (.lf 64655469 71540664) (.lf 74895023 82950452)) (.spT (.lf 64623899 71143967) (.lf 74858453 82548184))))) (.spC (.spC (.spC (.spT (.lf 64592205 71073812) (.lf 74821740 82180164)) (.spT (.lf 64592205 70708472) (.lf 74821740 81814824))) (.spC (.spT (.lf 64592205 70380307) (.lf 74821740 81486659)) (.spT (.lf 64592205 70051500) (.lf 74821740 81157852)))) (.spC (.spC (.spT (.lf 64592205 69723656) (.lf 74821740 80830008)) (.spT (.lf 64592205 69394850) (.lf 74821740 80501202))) (.spC (.spT (.lf 64592190 69102651) (.lf 74821722 80209001)) (.spT (.lf 64623745 69097226) (.lf 74858274 79916586)))))) (.spC (.spC (.spC (.spC (.spT (.lf 64653822 68805090) (.lf 74893116 79629486)) (.spT (.lf 64685407 68543695) (.lf 74929702 79373379))) (.spC (.spT (.lf 64716992 68245552) (.lf 74966289 79080524)) (.spT (.lf 64780223 68015231) (.lf 75039534 78860789)))) (.spC (.spC (.spT (.lf 64843408 67748509) (.lf 75112726 78604645)) (.spT (.lf 64906731 67517851) (.lf 75186078 78384588))) (.spC (.spT (.lf 64970179 67544299) (.lf 75259574 78127676)) (.spT (.lf 65033626 67313476) (.lf 75333069 77907189))))) (.spC (.spC (.spC (.spT (.lf 65096458 67046394) (.lf 75405852 77650342)) (.spT (.lf 65223724 66878242) (.lf 75553273 77502921))) (.spC (.spT (.lf 65287590 66793893) (.lf 75627254 77281267)) (.spT (.lf 65383273 66593797) (.lf 75738090 77096539)))) (.spC (.spC (.spT (.lf 65478629 66393661) (.lf 75848547 76911721)) (.spT (.lf 65606642 66187740) (.lf 75996834 76726363))) (.spC (.spT (.lf 65702871 66172246) (.lf 76108303 76577678)) (.spT (.lf 65831322 66003108) (.lf 76257097 76428883))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B13_sub_105_p0 c4_B13_sub_105_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B13_sub_105_p2 c4_B13_sub_105_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B13_sub_105_p4 c4_B13_sub_105_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B13_sub_105_p6 c4_B13_sub_105_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39305236 44630065) (.lf 44424461 50443422)) (.spT (.lf 39286053 44502816) (.lf 44402780 50313336))) (.spC (.spT (.lf 39247688 44356681) (.lf 44359418 50161526)) (.spT (.lf 39247688 44248381) (.lf 44359418 50053227)))) (.spC (.spC (.spT (.lf 39209472 44102879) (.lf 44316225 49902072)) (.spT (.lf 39209472 43994685) (.lf 44316225 49793878))) (.spC (.spT (.lf 39190308 43954136) (.lf 44294565 49663982)) (.spT (.lf 39171182 43827217) (.lf 44272947 49534276))))) (.spC (.spC (.spC (.spT (.lf 39152149 43723629) (.lf 44251435 49427915)) (.spT (.lf 39133041 43596833) (.lf 44229838 49298336))) (.spC (.spT (.lf 39133041 43488639) (.lf 44229838 49190141)) (.spT (.lf 39046654 43380656) (.lf 44229838 49082158)))) (.spC (.spC (.spT (.lf 39008634 43257049) (.lf 44186771 48953000)) (.spT (.lf 39008634 43149171) (.lf 44186771 48845122))) (.spC (.spT (.lf 38989587 43044043) (.lf 44165196 48737213)) (.spT (.lf 38989587 42936218) (.lf 44165196 48629387)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38989494 42913517) (.lf 44165091 48520413)) (.spT (.lf 38989494 42805692) (.lf 44165091 48412588))) (.spC (.spT (.lf 38970465 42700688) (.lf 44143536 48304848)) (.spT (.lf 38970465 42614470) (.lf 44143536 48218630)))) (.spC (.spC (.spT (.lf 39056683 42506698) (.lf 44143536 48110857)) (.spT (.lf 39056683 42485143) (.lf 44143536 48003085))) (.spC (.spT (.lf 38970465 42312707) (.lf 44143536 47916867)) (.spT (.lf 39056683 42291153) (.lf 44143536 47809095))))) (.spC (.spC (.spC (.spT (.lf 39056683 42205692) (.lf 44143536 47723634)) (.spT (.lf 39056683 42119474) (.lf 44143536 47637416))) (.spC (.spT (.lf 39056683 42011702) (.lf 44143536 47529644)) (.spT (.lf 39056683 41925484) (.lf 44143536 47443426)))) (.spC (.spC (.spT (.lf 39056674 41839310) (.lf 44143526 47357250)) (.spT (.lf 39032615 41793528) (.lf 44165080 47271033))) (.spC (.spT (.lf 39075754 41750375) (.lf 44165091 47184752)) (.spT (.lf 39075754 41664115) (.lf 44165091 47098492))))))) = true) ∧
    (evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39093922 41578273) (.lf 44185625 47015177)) (.spT (.lf 39093922 41491973) (.lf 44185625 46928876))) (.spC (.spT (.lf 39113011 41403040) (.lf 44207200 46842598)) (.spT (.lf 39045725 41335627) (.lf 44228786 46777841)))) (.spC (.spC (.spT (.lf 39132100 41249349) (.lf 44228775 46691562)) (.spT (.lf 39151207 41181904) (.lf 44250371 46626774))) (.spC (.spT (.lf 39151179 41181918) (.lf 44250340 46540358)) (.spT (.lf 39189450 41111797) (.lf 44293595 46475474))))) (.spC (.spC (.spC (.spT (.lf 39189432 41025436) (.lf 44293574 46389111)) (.spT (.lf 39208577 40957901) (.lf 44315212 46324196))) (.spC (.spT (.lf 39227703 40890389) (.lf 44336830 46259302)) (.spT (.lf 39246866 40822788) (.lf 44358489 46194324)))) (.spC (.spC (.spT (.lf 39179275 40733633) (.lf 44380064 46107781)) (.spT (.lf 39285128 40752721) (.lf 44401734 46042771))) (.spC (.spT (.lf 39304357 40684963) (.lf 44423467 45977603)) (.spT (.lf 39323558 40617272) (.lf 44445169 45912497)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39342368 40550349) (.lf 44466429 45848107)) (.spT (.lf 39380807 40501727) (.lf 44509874 45804662))) (.spC (.spT (.lf 39400026 40433929) (.lf 44531597 45739451)) (.spT (.lf 39351480 40363447) (.lf 44575128 45674155)))) (.spC (.spC (.spT (.lf 39414302 40338953) (.lf 44596957 45608711)) (.spT (.lf 39409218 40246637) (.lf 44640530 45565138))) (.spC (.spT (.lf 39515710 40265835) (.lf 44662348 45499704)) (.spT (.lf 39554319 40217084) (.lf 44705985 45456067))))) (.spC (.spC (.spC (.spT (.lf 39573341 40149279) (.lf 44727484 45390781)) (.spT (.lf 39612005 40100457) (.lf 44771185 45347080))) (.spC (.spT (.lf 39650727 40051585) (.lf 44814949 45303337)) (.spT (.lf 39670087 39983374) (.lf 44836832 45237690)))) (.spC (.spC (.spT (.lf 39708818 39934362) (.lf 44880607 45193808)) (.spT (.lf 39747634 39885349) (.lf 44924479 45149936))) (.spC (.spT (.lf 39742536 39880208) (.lf 44968350 45106022)) (.spT (.lf 39825342 39875099) (.lf 45012308 45062065))))))) = true) ∧
    (evalC4Tree fn4_B13_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 64971416 73680455) (.lf 75261007 85439988)) (.spT (.lf 64907967 73397807) (.lf 75187510 84999005))) (.spC (.spT (.lf 64844519 72968380) (.lf 75114013 84558238)) (.spT (.lf 64781256 72539996) (.lf 75040731 84118546)))) (.spC (.spC (.spT (.lf 64718486 72261226) (.lf 74968020 83682135)) (.spT (.lf 64718486 71894813) (.lf 74968020 83315722))) (.spC (.spT (.lf 64655469 71540664) (.lf 74895023 82950452)) (.spT (.lf 64623899 71143967) (.lf 74858453 82548184))))) (.spC (.spC (.spC (.spT (.lf 64592205 71073812) (.lf 74821740 82180164)) (.spT (.lf 64592205 70708472) (.lf 74821740 81814824))) (.spC (.spT (.lf 64592205 70380307) (.lf 74821740 81486659)) (.spT (.lf 64592205 70051500) (.lf 74821740 81157852)))) (.spC (.spC (.spT (.lf 64592205 69723656) (.lf 74821740 80830008)) (.spT (.lf 64592205 69394850) (.lf 74821740 80501202))) (.spC (.spT (.lf 64592190 69102651) (.lf 74821722 80209001)) (.spT (.lf 64623745 69097226) (.lf 74858274 79916586)))))) (.spC (.spC (.spC (.spC (.spT (.lf 64653822 68805090) (.lf 74893116 79629486)) (.spT (.lf 64685407 68543695) (.lf 74929702 79373379))) (.spC (.spT (.lf 64716992 68245552) (.lf 74966289 79080524)) (.spT (.lf 64780223 68015231) (.lf 75039534 78860789)))) (.spC (.spC (.spT (.lf 64843408 67748509) (.lf 75112726 78604645)) (.spT (.lf 64906731 67517851) (.lf 75186078 78384588))) (.spC (.spT (.lf 64970179 67544299) (.lf 75259574 78127676)) (.spT (.lf 65033626 67313476) (.lf 75333069 77907189))))) (.spC (.spC (.spC (.spT (.lf 65096458 67046394) (.lf 75405852 77650342)) (.spT (.lf 65223724 66878242) (.lf 75553273 77502921))) (.spC (.spT (.lf 65287590 66793893) (.lf 75627254 77281267)) (.spT (.lf 65383273 66593797) (.lf 75738090 77096539)))) (.spC (.spC (.spT (.lf 65478629 66393661) (.lf 75848547 76911721)) (.spT (.lf 65606642 66187740) (.lf 75996834 76726363))) (.spC (.spT (.lf 65702871 66172246) (.lf 76108303 76577678)) (.spT (.lf 65831322 66003108) (.lf 76257097 76428883))))))) = true) :=
  ⟨c4_B13_sub_103, c4_B13_sub_104, c4_B13_sub_105⟩
