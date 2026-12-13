-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P08_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:17:33.318311+00:00
-- url     : https://prove2.me/submissions/8e61611e-3672-4e4a-9db1-d04a0d1c65d0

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

private theorem c4_B1a_sub_145_p0 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14961486 14961486) (.lf 16089272 16548328)) (.spT (.lf 14950338 14950338) (.lf 16073621 16532677))) (.lf 21915929 21915929)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_145_p1 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14939241 14939241) (.lf 16073591 16532722)) (.spT (.lf 14928196 14928196) (.lf 16057955 16517087))) (.lf 21901785 21901785)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_145_p2 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27483948 27483948) (.lf 29759076 30628420)) (.spT (.lf 27476243 27476243) (.lf 29759076 30628420))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_145_p3 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14917201 14917201) (.lf 16050118 16497519)) (.spT (.lf 14906258 14906258) (.lf 16034490 16497519))) (.lf 21887877 21887877)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_145_p4 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14895366 14895366) (.lf 16034459 16480218)) (.spT (.lf 14884524 14884524) (.lf 16018846 16472411))) (.lf 21874205 21874205)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_145_p5 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27468800 27468800) (.lf 29759090 30631042)) (.spT (.lf 27461618 27461618) (.lf 29759090 30616504))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_145_p6 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14873732 14873732) (.lf 16013943 16464955)) (.spT (.lf 14862991 14862991) (.lf 15998274 16449285))) (.lf 21860765 21860765)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_145_p7 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14852299 14852299) (.lf 15995397 16440080)) (.spT (.lf 14841657 14841657) (.lf 15979807 16432285))) (.lf 21847556 21847556)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_145_p8 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27454693 27454693) (.lf 29759090 30616347)) (.spT (.lf 27448024 27448024) (.lf 29759090 30616347))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_145_p9 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14831064 14831064) (.lf 15971989 16421935)) (.spT (.lf 14820521 14820521) (.lf 15964201 16406360))) (.lf 21834577 21834577)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_145_p10 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14810026 14810026) (.lf 15956376 16398614)) (.spT (.lf 14799580 14799580) (.lf 15948596 16390834))) (.lf 21821825 21821825)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_145_p11 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27441610 27441610) (.lf 29744560 30604413)) (.spT (.lf 27435448 27435448) (.lf 29744560 30589897))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_145 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14961486 14961486) (.lf 16089272 16548328)) (.spT (.lf 14950338 14950338) (.lf 16073621 16532677))) (.lf 21915929 21915929)) (.spT (.spC (.spT (.lf 14939241 14939241) (.lf 16073591 16532722)) (.spT (.lf 14928196 14928196) (.lf 16057955 16517087))) (.lf 21901785 21901785))) (.spC (.spT (.lf 27483948 27483948) (.lf 29759076 30628420)) (.spT (.lf 27476243 27476243) (.lf 29759076 30628420)))) (.spT (.spC (.spT (.spC (.spT (.lf 14917201 14917201) (.lf 16050118 16497519)) (.spT (.lf 14906258 14906258) (.lf 16034490 16497519))) (.lf 21887877 21887877)) (.spT (.spC (.spT (.lf 14895366 14895366) (.lf 16034459 16480218)) (.spT (.lf 14884524 14884524) (.lf 16018846 16472411))) (.lf 21874205 21874205))) (.spC (.spT (.lf 27468800 27468800) (.lf 29759090 30631042)) (.spT (.lf 27461618 27461618) (.lf 29759090 30616504))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14873732 14873732) (.lf 16013943 16464955)) (.spT (.lf 14862991 14862991) (.lf 15998274 16449285))) (.lf 21860765 21860765)) (.spT (.spC (.spT (.lf 14852299 14852299) (.lf 15995397 16440080)) (.spT (.lf 14841657 14841657) (.lf 15979807 16432285))) (.lf 21847556 21847556))) (.spC (.spT (.lf 27454693 27454693) (.lf 29759090 30616347)) (.spT (.lf 27448024 27448024) (.lf 29759090 30616347)))) (.spT (.spC (.spT (.spC (.spT (.lf 14831064 14831064) (.lf 15971989 16421935)) (.spT (.lf 14820521 14820521) (.lf 15964201 16406360))) (.lf 21834577 21834577)) (.spT (.spC (.spT (.lf 14810026 14810026) (.lf 15956376 16398614)) (.spT (.lf 14799580 14799580) (.lf 15948596 16390834))) (.lf 21821825 21821825))) (.spC (.spT (.lf 27441610 27441610) (.lf 29744560 30604413)) (.spT (.lf 27435448 27435448) (.lf 29744560 30589897)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩) (by decide +kernel) c4_B1a_sub_145_p0 c4_B1a_sub_145_p1) c4_B1a_sub_145_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩) (by decide +kernel) c4_B1a_sub_145_p3 c4_B1a_sub_145_p4) c4_B1a_sub_145_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩) (by decide +kernel) c4_B1a_sub_145_p6 c4_B1a_sub_145_p7) c4_B1a_sub_145_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩) (by decide +kernel) c4_B1a_sub_145_p9 c4_B1a_sub_145_p10) c4_B1a_sub_145_p11)))

private theorem c4_B1a_sub_146_p0 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14789183 14789183) (.lf 15941009 16379533)) (.spT (.lf 14778834 14778834) (.lf 15933233 16371757))) (.lf 21809299 21809299)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_146_p1 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14768533 14768533) (.lf 15925411 16357620)) (.spT (.lf 14758280 14758280) (.lf 15917642 16349851))) (.lf 21796997 21796997)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_146_p2 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27429537 27429537) (.lf 29744919 30593085)) (.spT (.lf 27423874 27423874) (.lf 29744919 30593085))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_146_p3 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14748075 14748075) (.lf 15902106 16334549)) (.spT (.lf 14737917 14737917) (.lf 15894345 16326789))) (.lf 21784917 21784917)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_146_p4 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14727807 14727807) (.lf 15886584 16316268)) (.spT (.lf 14717743 14717743) (.lf 15878823 16308508))) (.lf 21773058 21773058)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_146_p5 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27418459 27418459) (.lf 29744877 30578376)) (.spT (.lf 27413289 27413289) (.lf 29744877 30578376))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_146_p6 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14707726 14707726) (.lf 15871054 16298212)) (.spT (.lf 14697757 14697757) (.lf 15863301 16290458))) (.lf 21761417 21761417)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_146_p7 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14687833 14687833) (.lf 15855529 16281335)) (.spT (.lf 14677956 14677956) (.lf 15847779 16273586))) (.lf 21749994 21749994)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_146_p8 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27408362 27408362) (.lf 29759337 30580940)) (.spT (.lf 27403678 27403678) (.lf 29759337 30580940))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_146_p9 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14668125 14668125) (.lf 15832250 16261022)) (.spT (.lf 14658340 14658340) (.lf 15832250 16253284))) (.lf 21738786 21738786)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_146_p10 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14648600 14648600) (.lf 15816713 16237833)) (.spT (.lf 14638906 14638906) (.lf 15816713 16237833))) (.lf 21727792 21727792)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_146_p11 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27399234 27399234) (.lf 29744806 30566331)) (.spT (.lf 27395028 27395028) (.lf 29744806 30566331))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_146 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14789183 14789183) (.lf 15941009 16379533)) (.spT (.lf 14778834 14778834) (.lf 15933233 16371757))) (.lf 21809299 21809299)) (.spT (.spC (.spT (.lf 14768533 14768533) (.lf 15925411 16357620)) (.spT (.lf 14758280 14758280) (.lf 15917642 16349851))) (.lf 21796997 21796997))) (.spC (.spT (.lf 27429537 27429537) (.lf 29744919 30593085)) (.spT (.lf 27423874 27423874) (.lf 29744919 30593085)))) (.spT (.spC (.spT (.spC (.spT (.lf 14748075 14748075) (.lf 15902106 16334549)) (.spT (.lf 14737917 14737917) (.lf 15894345 16326789))) (.lf 21784917 21784917)) (.spT (.spC (.spT (.lf 14727807 14727807) (.lf 15886584 16316268)) (.spT (.lf 14717743 14717743) (.lf 15878823 16308508))) (.lf 21773058 21773058))) (.spC (.spT (.lf 27418459 27418459) (.lf 29744877 30578376)) (.spT (.lf 27413289 27413289) (.lf 29744877 30578376))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14707726 14707726) (.lf 15871054 16298212)) (.spT (.lf 14697757 14697757) (.lf 15863301 16290458))) (.lf 21761417 21761417)) (.spT (.spC (.spT (.lf 14687833 14687833) (.lf 15855529 16281335)) (.spT (.lf 14677956 14677956) (.lf 15847779 16273586))) (.lf 21749994 21749994))) (.spC (.spT (.lf 27408362 27408362) (.lf 29759337 30580940)) (.spT (.lf 27403678 27403678) (.lf 29759337 30580940)))) (.spT (.spC (.spT (.spC (.spT (.lf 14668125 14668125) (.lf 15832250 16261022)) (.spT (.lf 14658340 14658340) (.lf 15832250 16253284))) (.lf 21738786 21738786)) (.spT (.spC (.spT (.lf 14648600 14648600) (.lf 15816713 16237833)) (.spT (.lf 14638906 14638906) (.lf 15816713 16237833))) (.lf 21727792 21727792))) (.spC (.spT (.lf 27399234 27399234) (.lf 29744806 30566331)) (.spT (.lf 27395028 27395028) (.lf 29744806 30566331)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩) (by decide +kernel) c4_B1a_sub_146_p0 c4_B1a_sub_146_p1) c4_B1a_sub_146_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩) (by decide +kernel) c4_B1a_sub_146_p3 c4_B1a_sub_146_p4) c4_B1a_sub_146_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩) (by decide +kernel) c4_B1a_sub_146_p6 c4_B1a_sub_146_p7) c4_B1a_sub_146_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩) (by decide +kernel) c4_B1a_sub_146_p9 c4_B1a_sub_146_p10) c4_B1a_sub_146_p11)))

private theorem c4_B1a_sub_147_p0 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14629257 14629257) (.lf 15808993 16218413)) (.spT (.lf 14619654 14619654) (.lf 15801267 16210687))) (.lf 21717011 21717011)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_147_p1 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14610095 14610095) (.lf 15788152 16205317)) (.spT (.lf 14600581 14600581) (.lf 15788152 16197608))) (.lf 21706440 21706440)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_147_p2 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27391059 27391059) (.lf 29752369 30561906)) (.spT (.lf 27387326 27387326) (.lf 29752369 30561906))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_147_p3 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14591111 14591111) (.lf 15770148 16183084)) (.spT (.lf 14581686 14581686) (.lf 15762444 16175380))) (.lf 21696079 21696079)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_147_p4 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14572305 14572305) (.lf 15754736 16166327)) (.spT (.lf 14562968 14562968) (.lf 15754736 16158627))) (.lf 21685925 21685925)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_147_p5 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27383827 27383827) (.lf 29766890 30564626)) (.spT (.lf 27380560 27380560) (.lf 29766890 30564626))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_147_p6 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14553675 14553675) (.lf 15738275 16143458)) (.spT (.lf 14544425 14544425) (.lf 15730598 16135781))) (.lf 21675978 21675978)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_147_p7 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14535219 14535219) (.lf 15722950 16128204)) (.spT (.lf 14526057 14526057) (.lf 15715281 16120534))) (.lf 21666235 21666235)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_147_p8 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27377524 27377524) (.lf 29766869 30552743)) (.spT (.lf 27374718 27374718) (.lf 29766869 30552743))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_147_p9 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14516937 14516937) (.lf 15707611 16112972)) (.spT (.lf 14507860 14507860) (.lf 15699945 16105306))) (.lf 21656696 21656696)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_147_p10 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14498826 14498826) (.lf 15692301 16090075)) (.spT (.lf 14489834 14489834) (.lf 15684643 16082416))) (.lf 21647359 21647359)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_147_p11 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27372139 27372139) (.lf 29774031 30552736)) (.spT (.lf 27369787 27369787) (.lf 29774031 30552736))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_147 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14629257 14629257) (.lf 15808993 16218413)) (.spT (.lf 14619654 14619654) (.lf 15801267 16210687))) (.lf 21717011 21717011)) (.spT (.spC (.spT (.lf 14610095 14610095) (.lf 15788152 16205317)) (.spT (.lf 14600581 14600581) (.lf 15788152 16197608))) (.lf 21706440 21706440))) (.spC (.spT (.lf 27391059 27391059) (.lf 29752369 30561906)) (.spT (.lf 27387326 27387326) (.lf 29752369 30561906)))) (.spT (.spC (.spT (.spC (.spT (.lf 14591111 14591111) (.lf 15770148 16183084)) (.spT (.lf 14581686 14581686) (.lf 15762444 16175380))) (.lf 21696079 21696079)) (.spT (.spC (.spT (.lf 14572305 14572305) (.lf 15754736 16166327)) (.spT (.lf 14562968 14562968) (.lf 15754736 16158627))) (.lf 21685925 21685925))) (.spC (.spT (.lf 27383827 27383827) (.lf 29766890 30564626)) (.spT (.lf 27380560 27380560) (.lf 29766890 30564626))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14553675 14553675) (.lf 15738275 16143458)) (.spT (.lf 14544425 14544425) (.lf 15730598 16135781))) (.lf 21675978 21675978)) (.spT (.spC (.spT (.lf 14535219 14535219) (.lf 15722950 16128204)) (.spT (.lf 14526057 14526057) (.lf 15715281 16120534))) (.lf 21666235 21666235))) (.spC (.spT (.lf 27377524 27377524) (.lf 29766869 30552743)) (.spT (.lf 27374718 27374718) (.lf 29766869 30552743)))) (.spT (.spC (.spT (.spC (.spT (.lf 14516937 14516937) (.lf 15707611 16112972)) (.spT (.lf 14507860 14507860) (.lf 15699945 16105306))) (.lf 21656696 21656696)) (.spT (.spC (.spT (.lf 14498826 14498826) (.lf 15692301 16090075)) (.spT (.lf 14489834 14489834) (.lf 15684643 16082416))) (.lf 21647359 21647359))) (.spC (.spT (.lf 27372139 27372139) (.lf 29774031 30552736)) (.spT (.lf 27369787 27369787) (.lf 29774031 30552736)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩) (by decide +kernel) c4_B1a_sub_147_p0 c4_B1a_sub_147_p1) c4_B1a_sub_147_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩) (by decide +kernel) c4_B1a_sub_147_p3 c4_B1a_sub_147_p4) c4_B1a_sub_147_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩) (by decide +kernel) c4_B1a_sub_147_p6 c4_B1a_sub_147_p7) c4_B1a_sub_147_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩) (by decide +kernel) c4_B1a_sub_147_p9 c4_B1a_sub_147_p10) c4_B1a_sub_147_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14961486 14961486) (.lf 16089272 16548328)) (.spT (.lf 14950338 14950338) (.lf 16073621 16532677))) (.lf 21915929 21915929)) (.spT (.spC (.spT (.lf 14939241 14939241) (.lf 16073591 16532722)) (.spT (.lf 14928196 14928196) (.lf 16057955 16517087))) (.lf 21901785 21901785))) (.spC (.spT (.lf 27483948 27483948) (.lf 29759076 30628420)) (.spT (.lf 27476243 27476243) (.lf 29759076 30628420)))) (.spT (.spC (.spT (.spC (.spT (.lf 14917201 14917201) (.lf 16050118 16497519)) (.spT (.lf 14906258 14906258) (.lf 16034490 16497519))) (.lf 21887877 21887877)) (.spT (.spC (.spT (.lf 14895366 14895366) (.lf 16034459 16480218)) (.spT (.lf 14884524 14884524) (.lf 16018846 16472411))) (.lf 21874205 21874205))) (.spC (.spT (.lf 27468800 27468800) (.lf 29759090 30631042)) (.spT (.lf 27461618 27461618) (.lf 29759090 30616504))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14873732 14873732) (.lf 16013943 16464955)) (.spT (.lf 14862991 14862991) (.lf 15998274 16449285))) (.lf 21860765 21860765)) (.spT (.spC (.spT (.lf 14852299 14852299) (.lf 15995397 16440080)) (.spT (.lf 14841657 14841657) (.lf 15979807 16432285))) (.lf 21847556 21847556))) (.spC (.spT (.lf 27454693 27454693) (.lf 29759090 30616347)) (.spT (.lf 27448024 27448024) (.lf 29759090 30616347)))) (.spT (.spC (.spT (.spC (.spT (.lf 14831064 14831064) (.lf 15971989 16421935)) (.spT (.lf 14820521 14820521) (.lf 15964201 16406360))) (.lf 21834577 21834577)) (.spT (.spC (.spT (.lf 14810026 14810026) (.lf 15956376 16398614)) (.spT (.lf 14799580 14799580) (.lf 15948596 16390834))) (.lf 21821825 21821825))) (.spC (.spT (.lf 27441610 27441610) (.lf 29744560 30604413)) (.spT (.lf 27435448 27435448) (.lf 29744560 30589897)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14789183 14789183) (.lf 15941009 16379533)) (.spT (.lf 14778834 14778834) (.lf 15933233 16371757))) (.lf 21809299 21809299)) (.spT (.spC (.spT (.lf 14768533 14768533) (.lf 15925411 16357620)) (.spT (.lf 14758280 14758280) (.lf 15917642 16349851))) (.lf 21796997 21796997))) (.spC (.spT (.lf 27429537 27429537) (.lf 29744919 30593085)) (.spT (.lf 27423874 27423874) (.lf 29744919 30593085)))) (.spT (.spC (.spT (.spC (.spT (.lf 14748075 14748075) (.lf 15902106 16334549)) (.spT (.lf 14737917 14737917) (.lf 15894345 16326789))) (.lf 21784917 21784917)) (.spT (.spC (.spT (.lf 14727807 14727807) (.lf 15886584 16316268)) (.spT (.lf 14717743 14717743) (.lf 15878823 16308508))) (.lf 21773058 21773058))) (.spC (.spT (.lf 27418459 27418459) (.lf 29744877 30578376)) (.spT (.lf 27413289 27413289) (.lf 29744877 30578376))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14707726 14707726) (.lf 15871054 16298212)) (.spT (.lf 14697757 14697757) (.lf 15863301 16290458))) (.lf 21761417 21761417)) (.spT (.spC (.spT (.lf 14687833 14687833) (.lf 15855529 16281335)) (.spT (.lf 14677956 14677956) (.lf 15847779 16273586))) (.lf 21749994 21749994))) (.spC (.spT (.lf 27408362 27408362) (.lf 29759337 30580940)) (.spT (.lf 27403678 27403678) (.lf 29759337 30580940)))) (.spT (.spC (.spT (.spC (.spT (.lf 14668125 14668125) (.lf 15832250 16261022)) (.spT (.lf 14658340 14658340) (.lf 15832250 16253284))) (.lf 21738786 21738786)) (.spT (.spC (.spT (.lf 14648600 14648600) (.lf 15816713 16237833)) (.spT (.lf 14638906 14638906) (.lf 15816713 16237833))) (.lf 21727792 21727792))) (.spC (.spT (.lf 27399234 27399234) (.lf 29744806 30566331)) (.spT (.lf 27395028 27395028) (.lf 29744806 30566331)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14629257 14629257) (.lf 15808993 16218413)) (.spT (.lf 14619654 14619654) (.lf 15801267 16210687))) (.lf 21717011 21717011)) (.spT (.spC (.spT (.lf 14610095 14610095) (.lf 15788152 16205317)) (.spT (.lf 14600581 14600581) (.lf 15788152 16197608))) (.lf 21706440 21706440))) (.spC (.spT (.lf 27391059 27391059) (.lf 29752369 30561906)) (.spT (.lf 27387326 27387326) (.lf 29752369 30561906)))) (.spT (.spC (.spT (.spC (.spT (.lf 14591111 14591111) (.lf 15770148 16183084)) (.spT (.lf 14581686 14581686) (.lf 15762444 16175380))) (.lf 21696079 21696079)) (.spT (.spC (.spT (.lf 14572305 14572305) (.lf 15754736 16166327)) (.spT (.lf 14562968 14562968) (.lf 15754736 16158627))) (.lf 21685925 21685925))) (.spC (.spT (.lf 27383827 27383827) (.lf 29766890 30564626)) (.spT (.lf 27380560 27380560) (.lf 29766890 30564626))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14553675 14553675) (.lf 15738275 16143458)) (.spT (.lf 14544425 14544425) (.lf 15730598 16135781))) (.lf 21675978 21675978)) (.spT (.spC (.spT (.lf 14535219 14535219) (.lf 15722950 16128204)) (.spT (.lf 14526057 14526057) (.lf 15715281 16120534))) (.lf 21666235 21666235))) (.spC (.spT (.lf 27377524 27377524) (.lf 29766869 30552743)) (.spT (.lf 27374718 27374718) (.lf 29766869 30552743)))) (.spT (.spC (.spT (.spC (.spT (.lf 14516937 14516937) (.lf 15707611 16112972)) (.spT (.lf 14507860 14507860) (.lf 15699945 16105306))) (.lf 21656696 21656696)) (.spT (.spC (.spT (.lf 14498826 14498826) (.lf 15692301 16090075)) (.spT (.lf 14489834 14489834) (.lf 15684643 16082416))) (.lf 21647359 21647359))) (.spC (.spT (.lf 27372139 27372139) (.lf 29774031 30552736)) (.spT (.lf 27369787 27369787) (.lf 29774031 30552736)))))) = true) :=
  ⟨c4_B1a_sub_145, c4_B1a_sub_146, c4_B1a_sub_147⟩
