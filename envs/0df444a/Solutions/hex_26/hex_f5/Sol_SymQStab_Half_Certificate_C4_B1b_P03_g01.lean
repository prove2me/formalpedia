-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:54.100607+00:00
-- url     : https://prove2.me/submissions/b81091ca-1ec4-4a78-9bd3-a1f01cf918eb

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_60_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10200133 10200133) (.lf 11150699 12004832)) (.spT (.lf 10185702 10185702) (.lf 11139831 11988529))) (.lf 17163888 17163888)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_60_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10171333 10171333) (.lf 11118158 11972848)) (.spT (.lf 10157024 10157024) (.lf 11112734 11962001))) (.lf 17141366 17141366)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_60_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22740669 22740669) (.lf 24518839 26463363)) (.spT (.lf 22723122 22723122) (.lf 24506885 26439454))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_60_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10142775 10142775) (.lf 11096464 11949768)) (.spT (.lf 10128586 10128586) (.lf 11085638 11933529))) (.lf 17119076 17119076)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_60_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10114456 10114456) (.lf 11074833 11916420)) (.spT (.lf 10100386 10100386) (.lf 11058626 11900213))) (.lf 17097014 17097014)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_60_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22705798 22705798) (.lf 24497961 26432259)) (.spT (.lf 22688695 22688695) (.lf 24485994 26408323))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_60_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10086375 10086375) (.lf 11047832 11890592)) (.spT (.lf 10072422 10072422) (.lf 11037043 11874409))) (.lf 17075179 17075179)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_60_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10058526 10058526) (.lf 11020884 11858563)) (.spT (.lf 10044689 10044689) (.lf 11010110 11847790))) (.lf 16386830 17652923)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_60_p8 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22671810 22671810) (.lf 24474049 26395546)) (.spT (.lf 22655140 22655140) (.lf 24462105 26383601))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_60_p9 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10030909 10030909) (.lf 10993998 11827381)) (.spT (.lf 10017186 10017186) (.lf 10983241 11816624))) (.lf 16362849 17624019)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_60_p10 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10003520 10003520) (.lf 10972661 11806462)) (.spT (.lf 9989910 9989910) (.lf 10956634 11790436))) (.lf 16330859 17591611)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_60_p11 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22638682 22638682) (.lf 24450160 26364320)) (.spT (.lf 22622434 22622434) (.lf 24438234 26352393))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_60 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10200133 10200133) (.lf 11150699 12004832)) (.spT (.lf 10185702 10185702) (.lf 11139831 11988529))) (.lf 17163888 17163888)) (.spT (.spC (.spT (.lf 10171333 10171333) (.lf 11118158 11972848)) (.spT (.lf 10157024 10157024) (.lf 11112734 11962001))) (.lf 17141366 17141366))) (.spC (.spT (.lf 22740669 22740669) (.lf 24518839 26463363)) (.spT (.lf 22723122 22723122) (.lf 24506885 26439454)))) (.spT (.spC (.spT (.spC (.spT (.lf 10142775 10142775) (.lf 11096464 11949768)) (.spT (.lf 10128586 10128586) (.lf 11085638 11933529))) (.lf 17119076 17119076)) (.spT (.spC (.spT (.lf 10114456 10114456) (.lf 11074833 11916420)) (.spT (.lf 10100386 10100386) (.lf 11058626 11900213))) (.lf 17097014 17097014))) (.spC (.spT (.lf 22705798 22705798) (.lf 24497961 26432259)) (.spT (.lf 22688695 22688695) (.lf 24485994 26408323))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10086375 10086375) (.lf 11047832 11890592)) (.spT (.lf 10072422 10072422) (.lf 11037043 11874409))) (.lf 17075179 17075179)) (.spT (.spC (.spT (.lf 10058526 10058526) (.lf 11020884 11858563)) (.spT (.lf 10044689 10044689) (.lf 11010110 11847790))) (.lf 16386830 17652923))) (.spC (.spT (.lf 22671810 22671810) (.lf 24474049 26395546)) (.spT (.lf 22655140 22655140) (.lf 24462105 26383601)))) (.spT (.spC (.spT (.spC (.spT (.lf 10030909 10030909) (.lf 10993998 11827381)) (.spT (.lf 10017186 10017186) (.lf 10983241 11816624))) (.lf 16362849 17624019)) (.spT (.spC (.spT (.lf 10003520 10003520) (.lf 10972661 11806462)) (.spT (.lf 9989910 9989910) (.lf 10956634 11790436))) (.lf 16330859 17591611))) (.spC (.spT (.lf 22638682 22638682) (.lf 24450160 26364320)) (.spT (.lf 22622434 22622434) (.lf 24438234 26352393)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩) (by decide +kernel) c4_B1b_sub_60_p0 c4_B1b_sub_60_p1) c4_B1b_sub_60_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩) (by decide +kernel) c4_B1b_sub_60_p3 c4_B1b_sub_60_p4) c4_B1b_sub_60_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩) (by decide +kernel) c4_B1b_sub_60_p6 c4_B1b_sub_60_p7) c4_B1b_sub_60_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩) (by decide +kernel) c4_B1b_sub_60_p9 c4_B1b_sub_60_p10) c4_B1b_sub_60_p11)))

private theorem c4_B1b_sub_61_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9976356 9976356) (.lf 10946010 11781224)) (.spT (.lf 9962857 9962857) (.lf 10935347 11770560))) (.lf 16299130 17560464)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_61_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9949414 9949414) (.lf 10919247 11754878)) (.spT (.lf 9936026 9936026) (.lf 10908605 11744235))) (.lf 16267202 17528119)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_61_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22606393 22606393) (.lf 24414560 26328032)) (.spT (.lf 22590557 22590557) (.lf 24402657 26316129))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_61_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9922692 9922692) (.lf 10895798 11726839)) (.spT (.lf 9909413 9909413) (.lf 10885168 11716209))) (.lf 16248104 17509299)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_61_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9896188 9896188) (.lf 10869357 11700872)) (.spT (.lf 9883016 9883016) (.lf 10858747 11690263))) (.lf 16269580 17530363)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_61_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22574923 22574923) (.lf 24405462 26306147)) (.spT (.lf 22559488 22559488) (.lf 24381628 26282313))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_61_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9869898 9869898) (.lf 10848148 11680905)) (.spT (.lf 9856832 9856832) (.lf 10826971 11654433))) (.lf 16237834 17499021)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_61_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9843820 9843820) (.lf 10821738 11654705)) (.spT (.lf 9830860 9830860) (.lf 10800581 11628259))) (.lf 16222054 17483035)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_61_p8 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22544251 22544251) (.lf 24369735 26269574)) (.spT (.lf 22529208 22529208) (.lf 24357841 26257681))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_61_p9 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9817951 9817951) (.lf 10789962 11616313)) (.spT (.lf 9805095 9805095) (.lf 10779455 11605807))) (.lf 16190401 17438653)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_61_p10 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9792290 9792290) (.lf 10768969 11595731)) (.spT (.lf 9779536 9779536) (.lf 10758484 11585245))) (.lf 16158903 17406743)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_61_p11 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22514357 22514357) (.lf 24345924 26244921)) (.spT (.lf 22499697 22499697) (.lf 24334054 26233050))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_61 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9976356 9976356) (.lf 10946010 11781224)) (.spT (.lf 9962857 9962857) (.lf 10935347 11770560))) (.lf 16299130 17560464)) (.spT (.spC (.spT (.lf 9949414 9949414) (.lf 10919247 11754878)) (.spT (.lf 9936026 9936026) (.lf 10908605 11744235))) (.lf 16267202 17528119))) (.spC (.spT (.lf 22606393 22606393) (.lf 24414560 26328032)) (.spT (.lf 22590557 22590557) (.lf 24402657 26316129)))) (.spT (.spC (.spT (.spC (.spT (.lf 9922692 9922692) (.lf 10895798 11726839)) (.spT (.lf 9909413 9909413) (.lf 10885168 11716209))) (.lf 16248104 17509299)) (.spT (.spC (.spT (.lf 9896188 9896188) (.lf 10869357 11700872)) (.spT (.lf 9883016 9883016) (.lf 10858747 11690263))) (.lf 16269580 17530363))) (.spC (.spT (.lf 22574923 22574923) (.lf 24405462 26306147)) (.spT (.lf 22559488 22559488) (.lf 24381628 26282313))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9869898 9869898) (.lf 10848148 11680905)) (.spT (.lf 9856832 9856832) (.lf 10826971 11654433))) (.lf 16237834 17499021)) (.spT (.spC (.spT (.lf 9843820 9843820) (.lf 10821738 11654705)) (.spT (.lf 9830860 9830860) (.lf 10800581 11628259))) (.lf 16222054 17483035))) (.spC (.spT (.lf 22544251 22544251) (.lf 24369735 26269574)) (.spT (.lf 22529208 22529208) (.lf 24357841 26257681)))) (.spT (.spC (.spT (.spC (.spT (.lf 9817951 9817951) (.lf 10789962 11616313)) (.spT (.lf 9805095 9805095) (.lf 10779455 11605807))) (.lf 16190401 17438653)) (.spT (.spC (.spT (.lf 9792290 9792290) (.lf 10768969 11595731)) (.spT (.lf 9779536 9779536) (.lf 10758484 11585245))) (.lf 16158903 17406743))) (.spC (.spT (.lf 22514357 22514357) (.lf 24345924 26244921)) (.spT (.lf 22499697 22499697) (.lf 24334054 26233050)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩) (by decide +kernel) c4_B1b_sub_61_p0 c4_B1b_sub_61_p1) c4_B1b_sub_61_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩) (by decide +kernel) c4_B1b_sub_61_p3 c4_B1b_sub_61_p4) c4_B1b_sub_61_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩) (by decide +kernel) c4_B1b_sub_61_p6 c4_B1b_sub_61_p7) c4_B1b_sub_61_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩) (by decide +kernel) c4_B1b_sub_61_p9 c4_B1b_sub_61_p10) c4_B1b_sub_61_p11)))

private theorem c4_B1b_sub_62_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9766833 9766833) (.lf 10753187 11580887)) (.spT (.lf 9754181 9754181) (.lf 10737481 11565182))) (.lf 16187778 17435941)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_62_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9741578 9741578) (.lf 10727015 11554921)) (.spT (.lf 9729026 9729026) (.lf 10716555 11544461))) (.lf 16119494 17367452)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_62_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22485224 22485224) (.lf 24324690 26223018)) (.spT (.lf 22470936 22470936) (.lf 24300912 26199240))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_62_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9716524 9716524) (.lf 10700865 11530019)) (.spT (.lf 9704070 9704070) (.lf 10690425 11519579))) (.lf 16140445 17388832)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_62_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9691666 9691666) (.lf 10674780 11498924)) (.spT (.lf 9679311 9679311) (.lf 10669566 11493709))) (.lf 16124699 17372880)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_62_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22456832 22456832) (.lf 24300959 26210312)) (.spT (.lf 22442909 22442909) (.lf 24289093 26198446))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_62_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9667004 9667004) (.lf 10653934 11479334)) (.spT (.lf 9654746 9654746) (.lf 10643524 11468924))) (.lf 16093209 17341819)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_62_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9642535 9642535) (.lf 10633125 11458944)) (.spT (.lf 9630373 9630373) (.lf 10622736 11448555))) (.lf 16061777 17309979)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_62_p8 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22429164 22429164) (.lf 24277187 26185677)) (.spT (.lf 22415597 22415597) (.lf 24265344 26173834))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_62_p9 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9618257 9618257) (.lf 10607209 11429196)) (.spT (.lf 9606189 9606189) (.lf 10591648 11413635))) (.lf 16038299 17287239)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_62_p10 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9594167 9594167) (.lf 10591302 11413554)) (.spT (.lf 9582193 9582193) (.lf 10575833 11398085))) (.lf 16022621 17271357)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_62_p11 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22402203 22402203) (.lf 24253444 26160859)) (.spT (.lf 22388983 22388983) (.lf 24229817 26137232))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_62 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9766833 9766833) (.lf 10753187 11580887)) (.spT (.lf 9754181 9754181) (.lf 10737481 11565182))) (.lf 16187778 17435941)) (.spT (.spC (.spT (.lf 9741578 9741578) (.lf 10727015 11554921)) (.spT (.lf 9729026 9729026) (.lf 10716555 11544461))) (.lf 16119494 17367452))) (.spC (.spT (.lf 22485224 22485224) (.lf 24324690 26223018)) (.spT (.lf 22470936 22470936) (.lf 24300912 26199240)))) (.spT (.spC (.spT (.spC (.spT (.lf 9716524 9716524) (.lf 10700865 11530019)) (.spT (.lf 9704070 9704070) (.lf 10690425 11519579))) (.lf 16140445 17388832)) (.spT (.spC (.spT (.lf 9691666 9691666) (.lf 10674780 11498924)) (.spT (.lf 9679311 9679311) (.lf 10669566 11493709))) (.lf 16124699 17372880))) (.spC (.spT (.lf 22456832 22456832) (.lf 24300959 26210312)) (.spT (.lf 22442909 22442909) (.lf 24289093 26198446))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9667004 9667004) (.lf 10653934 11479334)) (.spT (.lf 9654746 9654746) (.lf 10643524 11468924))) (.lf 16093209 17341819)) (.spT (.spC (.spT (.lf 9642535 9642535) (.lf 10633125 11458944)) (.spT (.lf 9630373 9630373) (.lf 10622736 11448555))) (.lf 16061777 17309979))) (.spC (.spT (.lf 22429164 22429164) (.lf 24277187 26185677)) (.spT (.lf 22415597 22415597) (.lf 24265344 26173834)))) (.spT (.spC (.spT (.spC (.spT (.lf 9618257 9618257) (.lf 10607209 11429196)) (.spT (.lf 9606189 9606189) (.lf 10591648 11413635))) (.lf 16038299 17287239)) (.spT (.spC (.spT (.lf 9594167 9594167) (.lf 10591302 11413554)) (.spT (.lf 9582193 9582193) (.lf 10575833 11398085))) (.lf 16022621 17271357))) (.spC (.spT (.lf 22402203 22402203) (.lf 24253444 26160859)) (.spT (.lf 22388983 22388983) (.lf 24229817 26137232)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩) (by decide +kernel) c4_B1b_sub_62_p0 c4_B1b_sub_62_p1) c4_B1b_sub_62_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩) (by decide +kernel) c4_B1b_sub_62_p3 c4_B1b_sub_62_p4) c4_B1b_sub_62_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩) (by decide +kernel) c4_B1b_sub_62_p6 c4_B1b_sub_62_p7) c4_B1b_sub_62_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩) (by decide +kernel) c4_B1b_sub_62_p9 c4_B1b_sub_62_p10) c4_B1b_sub_62_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10200133 10200133) (.lf 11150699 12004832)) (.spT (.lf 10185702 10185702) (.lf 11139831 11988529))) (.lf 17163888 17163888)) (.spT (.spC (.spT (.lf 10171333 10171333) (.lf 11118158 11972848)) (.spT (.lf 10157024 10157024) (.lf 11112734 11962001))) (.lf 17141366 17141366))) (.spC (.spT (.lf 22740669 22740669) (.lf 24518839 26463363)) (.spT (.lf 22723122 22723122) (.lf 24506885 26439454)))) (.spT (.spC (.spT (.spC (.spT (.lf 10142775 10142775) (.lf 11096464 11949768)) (.spT (.lf 10128586 10128586) (.lf 11085638 11933529))) (.lf 17119076 17119076)) (.spT (.spC (.spT (.lf 10114456 10114456) (.lf 11074833 11916420)) (.spT (.lf 10100386 10100386) (.lf 11058626 11900213))) (.lf 17097014 17097014))) (.spC (.spT (.lf 22705798 22705798) (.lf 24497961 26432259)) (.spT (.lf 22688695 22688695) (.lf 24485994 26408323))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10086375 10086375) (.lf 11047832 11890592)) (.spT (.lf 10072422 10072422) (.lf 11037043 11874409))) (.lf 17075179 17075179)) (.spT (.spC (.spT (.lf 10058526 10058526) (.lf 11020884 11858563)) (.spT (.lf 10044689 10044689) (.lf 11010110 11847790))) (.lf 16386830 17652923))) (.spC (.spT (.lf 22671810 22671810) (.lf 24474049 26395546)) (.spT (.lf 22655140 22655140) (.lf 24462105 26383601)))) (.spT (.spC (.spT (.spC (.spT (.lf 10030909 10030909) (.lf 10993998 11827381)) (.spT (.lf 10017186 10017186) (.lf 10983241 11816624))) (.lf 16362849 17624019)) (.spT (.spC (.spT (.lf 10003520 10003520) (.lf 10972661 11806462)) (.spT (.lf 9989910 9989910) (.lf 10956634 11790436))) (.lf 16330859 17591611))) (.spC (.spT (.lf 22638682 22638682) (.lf 24450160 26364320)) (.spT (.lf 22622434 22622434) (.lf 24438234 26352393)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9976356 9976356) (.lf 10946010 11781224)) (.spT (.lf 9962857 9962857) (.lf 10935347 11770560))) (.lf 16299130 17560464)) (.spT (.spC (.spT (.lf 9949414 9949414) (.lf 10919247 11754878)) (.spT (.lf 9936026 9936026) (.lf 10908605 11744235))) (.lf 16267202 17528119))) (.spC (.spT (.lf 22606393 22606393) (.lf 24414560 26328032)) (.spT (.lf 22590557 22590557) (.lf 24402657 26316129)))) (.spT (.spC (.spT (.spC (.spT (.lf 9922692 9922692) (.lf 10895798 11726839)) (.spT (.lf 9909413 9909413) (.lf 10885168 11716209))) (.lf 16248104 17509299)) (.spT (.spC (.spT (.lf 9896188 9896188) (.lf 10869357 11700872)) (.spT (.lf 9883016 9883016) (.lf 10858747 11690263))) (.lf 16269580 17530363))) (.spC (.spT (.lf 22574923 22574923) (.lf 24405462 26306147)) (.spT (.lf 22559488 22559488) (.lf 24381628 26282313))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9869898 9869898) (.lf 10848148 11680905)) (.spT (.lf 9856832 9856832) (.lf 10826971 11654433))) (.lf 16237834 17499021)) (.spT (.spC (.spT (.lf 9843820 9843820) (.lf 10821738 11654705)) (.spT (.lf 9830860 9830860) (.lf 10800581 11628259))) (.lf 16222054 17483035))) (.spC (.spT (.lf 22544251 22544251) (.lf 24369735 26269574)) (.spT (.lf 22529208 22529208) (.lf 24357841 26257681)))) (.spT (.spC (.spT (.spC (.spT (.lf 9817951 9817951) (.lf 10789962 11616313)) (.spT (.lf 9805095 9805095) (.lf 10779455 11605807))) (.lf 16190401 17438653)) (.spT (.spC (.spT (.lf 9792290 9792290) (.lf 10768969 11595731)) (.spT (.lf 9779536 9779536) (.lf 10758484 11585245))) (.lf 16158903 17406743))) (.spC (.spT (.lf 22514357 22514357) (.lf 24345924 26244921)) (.spT (.lf 22499697 22499697) (.lf 24334054 26233050)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9766833 9766833) (.lf 10753187 11580887)) (.spT (.lf 9754181 9754181) (.lf 10737481 11565182))) (.lf 16187778 17435941)) (.spT (.spC (.spT (.lf 9741578 9741578) (.lf 10727015 11554921)) (.spT (.lf 9729026 9729026) (.lf 10716555 11544461))) (.lf 16119494 17367452))) (.spC (.spT (.lf 22485224 22485224) (.lf 24324690 26223018)) (.spT (.lf 22470936 22470936) (.lf 24300912 26199240)))) (.spT (.spC (.spT (.spC (.spT (.lf 9716524 9716524) (.lf 10700865 11530019)) (.spT (.lf 9704070 9704070) (.lf 10690425 11519579))) (.lf 16140445 17388832)) (.spT (.spC (.spT (.lf 9691666 9691666) (.lf 10674780 11498924)) (.spT (.lf 9679311 9679311) (.lf 10669566 11493709))) (.lf 16124699 17372880))) (.spC (.spT (.lf 22456832 22456832) (.lf 24300959 26210312)) (.spT (.lf 22442909 22442909) (.lf 24289093 26198446))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9667004 9667004) (.lf 10653934 11479334)) (.spT (.lf 9654746 9654746) (.lf 10643524 11468924))) (.lf 16093209 17341819)) (.spT (.spC (.spT (.lf 9642535 9642535) (.lf 10633125 11458944)) (.spT (.lf 9630373 9630373) (.lf 10622736 11448555))) (.lf 16061777 17309979))) (.spC (.spT (.lf 22429164 22429164) (.lf 24277187 26185677)) (.spT (.lf 22415597 22415597) (.lf 24265344 26173834)))) (.spT (.spC (.spT (.spC (.spT (.lf 9618257 9618257) (.lf 10607209 11429196)) (.spT (.lf 9606189 9606189) (.lf 10591648 11413635))) (.lf 16038299 17287239)) (.spT (.spC (.spT (.lf 9594167 9594167) (.lf 10591302 11413554)) (.spT (.lf 9582193 9582193) (.lf 10575833 11398085))) (.lf 16022621 17271357))) (.spC (.spT (.lf 22402203 22402203) (.lf 24253444 26160859)) (.spT (.lf 22388983 22388983) (.lf 24229817 26137232)))))) = true) :=
  ⟨c4_B1b_sub_60, c4_B1b_sub_61, c4_B1b_sub_62⟩
