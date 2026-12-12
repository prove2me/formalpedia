-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P13_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:14:48.528732+00:00
-- url     : https://prove2.me/submissions/7f0a0edf-cde2-41cd-a7fb-a77d7ddb8ade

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

private theorem c4_B0a_sub_199_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14900562 14900562) (.lf 16263884 16311349)) (.spT (.lf 14892145 14892145) (.lf 16255939 16303403))) (.lf 21832014 21832014)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_199_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14883765 14883765) (.lf 16240056 16287536)) (.spT (.lf 14875421 14875421) (.lf 16240056 16287536))) (.lf 21807451 21807451)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_199_p2 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27380547 27380547) (.lf 30084673 30216021)) (.spT (.lf 27349741 27349741) (.lf 30055322 30171995))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_199_p3 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14867113 14867113) (.lf 16224220 16273110)) (.spT (.lf 14858841 14858841) (.lf 16216294 16265185))) (.lf 21783098 21783098)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_199_p4 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14850604 14850604) (.lf 16208369 16255918)) (.spT (.lf 14842403 14842403) (.lf 16192525 16240074))) (.lf 21758955 21758955)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_199_p5 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27319199 27319199) (.lf 30029849 30142602)) (.spT (.lf 27288919 27288919) (.lf 29985838 30113262))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_199_p6 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14834237 14834237) (.lf 16184641 16240173)) (.spT (.lf 14826107 14826107) (.lf 16184641 16232263))) (.lf 21735019 21735019)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_199_p7 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14818012 14818012) (.lf 16168828 16224368)) (.spT (.lf 14809951 14809951) (.lf 16168828 16216465))) (.lf 21711290 21711290)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_199_p8 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27258901 27258901) (.lf 29967334 30083861)) (.spT (.lf 27229141 27229141) (.lf 29923500 30040027))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_199_p9 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14801926 14801926) (.lf 16153061 16200753)) (.spT (.lf 14793935 14793935) (.lf 16153061 16200753))) (.lf 21687767 21687767)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_199_p10 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14785980 14785980) (.lf 16137279 16184986)) (.spT (.lf 14778059 14778059) (.lf 16137279 16184986))) (.lf 21664447 21664447)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_199_p11 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27199639 27199639) (.lf 29894278 30010741)) (.spT (.lf 27170392 27170392) (.lf 29865113 29981575))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_199 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14900562 14900562) (.lf 16263884 16311349)) (.spT (.lf 14892145 14892145) (.lf 16255939 16303403))) (.lf 21832014 21832014)) (.spT (.spC (.spT (.lf 14883765 14883765) (.lf 16240056 16287536)) (.spT (.lf 14875421 14875421) (.lf 16240056 16287536))) (.lf 21807451 21807451))) (.spC (.spT (.lf 27380547 27380547) (.lf 30084673 30216021)) (.spT (.lf 27349741 27349741) (.lf 30055322 30171995)))) (.spT (.spC (.spT (.spC (.spT (.lf 14867113 14867113) (.lf 16224220 16273110)) (.spT (.lf 14858841 14858841) (.lf 16216294 16265185))) (.lf 21783098 21783098)) (.spT (.spC (.spT (.lf 14850604 14850604) (.lf 16208369 16255918)) (.spT (.lf 14842403 14842403) (.lf 16192525 16240074))) (.lf 21758955 21758955))) (.spC (.spT (.lf 27319199 27319199) (.lf 30029849 30142602)) (.spT (.lf 27288919 27288919) (.lf 29985838 30113262))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14834237 14834237) (.lf 16184641 16240173)) (.spT (.lf 14826107 14826107) (.lf 16184641 16232263))) (.lf 21735019 21735019)) (.spT (.spC (.spT (.lf 14818012 14818012) (.lf 16168828 16224368)) (.spT (.lf 14809951 14809951) (.lf 16168828 16216465))) (.lf 21711290 21711290))) (.spC (.spT (.lf 27258901 27258901) (.lf 29967334 30083861)) (.spT (.lf 27229141 27229141) (.lf 29923500 30040027)))) (.spT (.spC (.spT (.spC (.spT (.lf 14801926 14801926) (.lf 16153061 16200753)) (.spT (.lf 14793935 14793935) (.lf 16153061 16200753))) (.lf 21687767 21687767)) (.spT (.spC (.spT (.lf 14785980 14785980) (.lf 16137279 16184986)) (.spT (.lf 14778059 14778059) (.lf 16137279 16184986))) (.lf 21664447 21664447))) (.spC (.spT (.lf 27199639 27199639) (.lf 29894278 30010741)) (.spT (.lf 27170392 27170392) (.lf 29865113 29981575)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234359498199446456641546878976, 0, true⟩) (by decide +kernel) c4_B0a_sub_199_p0 c4_B0a_sub_199_p1) c4_B0a_sub_199_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234514240704357129175909269504, 0, true⟩) (by decide +kernel) c4_B0a_sub_199_p3 c4_B0a_sub_199_p4) c4_B0a_sub_199_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234668983209267801710271660032, 0, true⟩) (by decide +kernel) c4_B0a_sub_199_p6 c4_B0a_sub_199_p7) c4_B0a_sub_199_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234823725714178474244634050560, 0, true⟩) (by decide +kernel) c4_B0a_sub_199_p9 c4_B0a_sub_199_p10) c4_B0a_sub_199_p11)))

private theorem c4_B0a_sub_200_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14770172 14770172) (.lf 16120833 16176483)) (.spT (.lf 14762320 14762320) (.lf 16112953 16160724))) (.lf 21641329 21641329)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_200_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14754502 14754502) (.lf 16105120 16160771)) (.spT (.lf 14746718 14746718) (.lf 16097249 16145028))) (.lf 21618413 21618413)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_200_p2 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27141400 27141400) (.lf 29826368 29938751)) (.spT (.lf 27112660 27112660) (.lf 29797212 29909596))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_200_p3 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14738968 14738968) (.lf 16082859 16130520)) (.spT (.lf 14731252 14731252) (.lf 16082859 16130520))) (.lf 21595697 21595697)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_200_p4 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14723570 14723570) (.lf 16067145 16114821)) (.spT (.lf 14715922 14715922) (.lf 16067145 16114821))) (.lf 21573180 21573180)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_200_p5 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27084170 27084170) (.lf 29764355 29880488)) (.spT (.lf 27055930 27055930) (.lf 29735316 29851449))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_200_p6 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14708307 14708307) (.lf 16051477 16097878)) (.spT (.lf 14700726 14700726) (.lf 16051477 16090033))) (.lf 21550860 21550860)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_200_p7 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14693178 14693178) (.lf 16035794 16090040)) (.spT (.lf 14685664 14685664) (.lf 16027957 16074365))) (.lf 21528736 21528736)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_200_p8 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27027938 27027938) (.lf 29706278 29822347)) (.spT (.lf 27000191 27000191) (.lf 29677296 29778874))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_200_p9 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14678183 14678183) (.lf 16020157 16074460)) (.spT (.lf 14670735 14670735) (.lf 16012327 16058800))) (.lf 21506807 21506807)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_200_p10 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14663320 14663320) (.lf 16004497 16052320)) (.spT (.lf 14655938 14655938) (.lf 15996679 16044502))) (.lf 21485072 21485072)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_200_p11 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26972689 26972689) (.lf 29648314 29749857)) (.spT (.lf 26945431 26945431) (.lf 29619389 29720931))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_200 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14770172 14770172) (.lf 16120833 16176483)) (.spT (.lf 14762320 14762320) (.lf 16112953 16160724))) (.lf 21641329 21641329)) (.spT (.spC (.spT (.lf 14754502 14754502) (.lf 16105120 16160771)) (.spT (.lf 14746718 14746718) (.lf 16097249 16145028))) (.lf 21618413 21618413))) (.spC (.spT (.lf 27141400 27141400) (.lf 29826368 29938751)) (.spT (.lf 27112660 27112660) (.lf 29797212 29909596)))) (.spT (.spC (.spT (.spC (.spT (.lf 14738968 14738968) (.lf 16082859 16130520)) (.spT (.lf 14731252 14731252) (.lf 16082859 16130520))) (.lf 21595697 21595697)) (.spT (.spC (.spT (.lf 14723570 14723570) (.lf 16067145 16114821)) (.spT (.lf 14715922 14715922) (.lf 16067145 16114821))) (.lf 21573180 21573180))) (.spC (.spT (.lf 27084170 27084170) (.lf 29764355 29880488)) (.spT (.lf 27055930 27055930) (.lf 29735316 29851449))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14708307 14708307) (.lf 16051477 16097878)) (.spT (.lf 14700726 14700726) (.lf 16051477 16090033))) (.lf 21550860 21550860)) (.spT (.spC (.spT (.lf 14693178 14693178) (.lf 16035794 16090040)) (.spT (.lf 14685664 14685664) (.lf 16027957 16074365))) (.lf 21528736 21528736))) (.spC (.spT (.lf 27027938 27027938) (.lf 29706278 29822347)) (.spT (.lf 27000191 27000191) (.lf 29677296 29778874)))) (.spT (.spC (.spT (.spC (.spT (.lf 14678183 14678183) (.lf 16020157 16074460)) (.spT (.lf 14670735 14670735) (.lf 16012327 16058800))) (.lf 21506807 21506807)) (.spT (.spC (.spT (.lf 14663320 14663320) (.lf 16004497 16052320)) (.spT (.lf 14655938 14655938) (.lf 15996679 16044502))) (.lf 21485072 21485072))) (.spC (.spT (.lf 26972689 26972689) (.lf 29648314 29749857)) (.spT (.lf 26945431 26945431) (.lf 29619389 29720931)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234978468219089146778996441088, 0, true⟩) (by decide +kernel) c4_B0a_sub_200_p0 c4_B0a_sub_200_p1) c4_B0a_sub_200_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235133210723999819313358831616, 0, true⟩) (by decide +kernel) c4_B0a_sub_200_p3 c4_B0a_sub_200_p4) c4_B0a_sub_200_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235287953228910491847721222144, 0, true⟩) (by decide +kernel) c4_B0a_sub_200_p6 c4_B0a_sub_200_p7) c4_B0a_sub_200_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235442695733821164382083612672, 0, true⟩) (by decide +kernel) c4_B0a_sub_200_p9 c4_B0a_sub_200_p10) c4_B0a_sub_200_p11)))

private theorem c4_B0a_sub_201_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14648588 14648588) (.lf 15988898 16027604)) (.spT (.lf 14641272 14641272) (.lf 15981083 16027604))) (.lf 21463530 21463530)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_201_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14633988 14633988) (.lf 15973269 16021137)) (.spT (.lf 14626736 14626736) (.lf 15965465 16013334))) (.lf 21442179 21442179)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_201_p2 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26918413 26918413) (.lf 29590463 29691946)) (.spT (.lf 26891636 26891636) (.lf 29561594 29663078))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_201_p3 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14619517 14619517) (.lf 15956385 16009616)) (.spT (.lf 14612330 14612330) (.lf 15956385 15994019))) (.lf 21421018 21421018)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_201_p4 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14605176 14605176) (.lf 15940833 15994064)) (.spT (.lf 14598053 14598053) (.lf 15940833 15978482))) (.lf 21400047 21400047)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_201_p5 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26865097 26865097) (.lf 29532725 29636804)) (.spT (.lf 26838796 26838796) (.lf 29503913 29607992))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_201_p6 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14590963 14590963) (.lf 15926563 15971883)) (.spT (.lf 14583904 14583904) (.lf 15918783 15964102))) (.lf 21379263 21379263)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_201_p7 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14576877 14576877) (.lf 15911002 15962779)) (.spT (.lf 14569882 14569882) (.lf 15903226 15947226))) (.lf 21358667 21358667)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_201_p8 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26812730 26812730) (.lf 29475101 29579115)) (.spT (.lf 26786899 26786899) (.lf 29446344 29550359))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_201_p9 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14562919 14562919) (.lf 15895487 15940857)) (.spT (.lf 14555987 14555987) (.lf 15887722 15933092))) (.lf 21338256 21338256)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_201_p10 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14549087 14549087) (.lf 15879956 15931771)) (.spT (.lf 14542218 14542218) (.lf 15879956 15916248))) (.lf 21318029 21318029)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_201_p11 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26761301 26761301) (.lf 29417588 29521539)) (.spT (.lf 26735934 26735934) (.lf 29388888 29492839))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_201 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14648588 14648588) (.lf 15988898 16027604)) (.spT (.lf 14641272 14641272) (.lf 15981083 16027604))) (.lf 21463530 21463530)) (.spT (.spC (.spT (.lf 14633988 14633988) (.lf 15973269 16021137)) (.spT (.lf 14626736 14626736) (.lf 15965465 16013334))) (.lf 21442179 21442179))) (.spC (.spT (.lf 26918413 26918413) (.lf 29590463 29691946)) (.spT (.lf 26891636 26891636) (.lf 29561594 29663078)))) (.spT (.spC (.spT (.spC (.spT (.lf 14619517 14619517) (.lf 15956385 16009616)) (.spT (.lf 14612330 14612330) (.lf 15956385 15994019))) (.lf 21421018 21421018)) (.spT (.spC (.spT (.lf 14605176 14605176) (.lf 15940833 15994064)) (.spT (.lf 14598053 14598053) (.lf 15940833 15978482))) (.lf 21400047 21400047))) (.spC (.spT (.lf 26865097 26865097) (.lf 29532725 29636804)) (.spT (.lf 26838796 26838796) (.lf 29503913 29607992))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14590963 14590963) (.lf 15926563 15971883)) (.spT (.lf 14583904 14583904) (.lf 15918783 15964102))) (.lf 21379263 21379263)) (.spT (.spC (.spT (.lf 14576877 14576877) (.lf 15911002 15962779)) (.spT (.lf 14569882 14569882) (.lf 15903226 15947226))) (.lf 21358667 21358667))) (.spC (.spT (.lf 26812730 26812730) (.lf 29475101 29579115)) (.spT (.lf 26786899 26786899) (.lf 29446344 29550359)))) (.spT (.spC (.spT (.spC (.spT (.lf 14562919 14562919) (.lf 15895487 15940857)) (.spT (.lf 14555987 14555987) (.lf 15887722 15933092))) (.lf 21338256 21338256)) (.spT (.spC (.spT (.lf 14549087 14549087) (.lf 15879956 15931771)) (.spT (.lf 14542218 14542218) (.lf 15879956 15916248))) (.lf 21318029 21318029))) (.spC (.spT (.lf 26761301 26761301) (.lf 29417588 29521539)) (.spT (.lf 26735934 26735934) (.lf 29388888 29492839)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235597438238731836916446003200, 0, true⟩) (by decide +kernel) c4_B0a_sub_201_p0 c4_B0a_sub_201_p1) c4_B0a_sub_201_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235752180743642509450808393728, 0, true⟩) (by decide +kernel) c4_B0a_sub_201_p3 c4_B0a_sub_201_p4) c4_B0a_sub_201_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235906923248553181985170784256, 0, true⟩) (by decide +kernel) c4_B0a_sub_201_p6 c4_B0a_sub_201_p7) c4_B0a_sub_201_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236061665753463854519533174784, 0, true⟩) (by decide +kernel) c4_B0a_sub_201_p9 c4_B0a_sub_201_p10) c4_B0a_sub_201_p11)))

private theorem c4_B0a_sub_202_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14535380 14535380) (.lf 15864623 15916487)) (.spT (.lf 14528574 14528574) (.lf 15864623 15900979))) (.lf 21297987 21297987)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_202_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14521798 14521798) (.lf 15849123 15900987)) (.spT (.lf 14515054 14515054) (.lf 15849123 15885494))) (.lf 21278127 21278127)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_202_p2 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26710798 26710798) (.lf 29360468 29464368)) (.spT (.lf 26685890 26685890) (.lf 29346146 29435723))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_202_p3 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14508340 14508340) (.lf 15840119 15878018)) (.spT (.lf 14501658 14501658) (.lf 15832381 15870280))) (.lf 21258448 21258448)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_202_p4 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14495006 14495006) (.lf 15824662 15862568)) (.spT (.lf 14488384 14488384) (.lf 15824662 15862568))) (.lf 21238950 21238950)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_202_p5 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26661210 26661210) (.lf 29306964 29407052)) (.spT (.lf 26636757 26636757) (.lf 29292640 29378404))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_202_p6 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14481794 14481794) (.lf 15810477 15848275)) (.spT (.lf 14475233 14475233) (.lf 15802754 15840551))) (.lf 21219631 21219631)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_202_p7 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14468703 14468703) (.lf 15795030 15831521)) (.spT (.lf 14462204 14462204) (.lf 15795030 15831521))) (.lf 21200491 21200491)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_202_p8 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26612528 26612528) (.lf 29260262 29349777)) (.spT (.lf 26588523 26588523) (.lf 29231715 29321231))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_202_p9 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14455734 14455734) (.lf 15779628 15816172)) (.spT (.lf 14449295 14449295) (.lf 15779628 15816172))) (.lf 21181528 21181528)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_202_p10 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14442886 14442886) (.lf 15764210 15800770)) (.spT (.lf 14436507 14436507) (.lf 15764210 15800770))) (.lf 21162741 21162741)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_202_p11 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26564741 26564741) (.lf 29203169 29292649)) (.spT (.lf 26541180 26541180) (.lf 29188923 29278403))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_202 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14535380 14535380) (.lf 15864623 15916487)) (.spT (.lf 14528574 14528574) (.lf 15864623 15900979))) (.lf 21297987 21297987)) (.spT (.spC (.spT (.lf 14521798 14521798) (.lf 15849123 15900987)) (.spT (.lf 14515054 14515054) (.lf 15849123 15885494))) (.lf 21278127 21278127))) (.spC (.spT (.lf 26710798 26710798) (.lf 29360468 29464368)) (.spT (.lf 26685890 26685890) (.lf 29346146 29435723)))) (.spT (.spC (.spT (.spC (.spT (.lf 14508340 14508340) (.lf 15840119 15878018)) (.spT (.lf 14501658 14501658) (.lf 15832381 15870280))) (.lf 21258448 21258448)) (.spT (.spC (.spT (.lf 14495006 14495006) (.lf 15824662 15862568)) (.spT (.lf 14488384 14488384) (.lf 15824662 15862568))) (.lf 21238950 21238950))) (.spC (.spT (.lf 26661210 26661210) (.lf 29306964 29407052)) (.spT (.lf 26636757 26636757) (.lf 29292640 29378404))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14481794 14481794) (.lf 15810477 15848275)) (.spT (.lf 14475233 14475233) (.lf 15802754 15840551))) (.lf 21219631 21219631)) (.spT (.spC (.spT (.lf 14468703 14468703) (.lf 15795030 15831521)) (.spT (.lf 14462204 14462204) (.lf 15795030 15831521))) (.lf 21200491 21200491))) (.spC (.spT (.lf 26612528 26612528) (.lf 29260262 29349777)) (.spT (.lf 26588523 26588523) (.lf 29231715 29321231)))) (.spT (.spC (.spT (.spC (.spT (.lf 14455734 14455734) (.lf 15779628 15816172)) (.spT (.lf 14449295 14449295) (.lf 15779628 15816172))) (.lf 21181528 21181528)) (.spT (.spC (.spT (.lf 14442886 14442886) (.lf 15764210 15800770)) (.spT (.lf 14436507 14436507) (.lf 15764210 15800770))) (.lf 21162741 21162741))) (.spC (.spT (.lf 26564741 26564741) (.lf 29203169 29292649)) (.spT (.lf 26541180 26541180) (.lf 29188923 29278403)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236216408258374527053895565312, 0, true⟩) (by decide +kernel) c4_B0a_sub_202_p0 c4_B0a_sub_202_p1) c4_B0a_sub_202_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236371150763285199588257955840, 0, true⟩) (by decide +kernel) c4_B0a_sub_202_p3 c4_B0a_sub_202_p4) c4_B0a_sub_202_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236525893268195872122620346368, 0, true⟩) (by decide +kernel) c4_B0a_sub_202_p6 c4_B0a_sub_202_p7) c4_B0a_sub_202_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236680635773106544656982736896, 0, true⟩) (by decide +kernel) c4_B0a_sub_202_p9 c4_B0a_sub_202_p10) c4_B0a_sub_202_p11)))

private theorem c4_B0a_sub_203_p0 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14430158 14430158) (.lf 15748804 15793104)) (.spT (.lf 14423838 14423838) (.lf 15748804 15785407))) (.lf 21144130 21144130)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_203_p1 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14417548 14417548) (.lf 15741107 15776404)) (.spT (.lf 14411288 14411288) (.lf 15733413 15776404))) (.lf 21125694 21125694)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_203_p2 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26517839 26517839) (.lf 29160369 29249823)) (.spT (.lf 26494717 26494717) (.lf 29131920 29221374))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_203_p3 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14405058 14405058) (.lf 15725757 15762421)) (.spT (.lf 14398857 14398857) (.lf 15725757 15762421))) (.lf 21107431 21107431)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_203_p4 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14392685 14392685) (.lf 15710392 15754749)) (.spT (.lf 14386542 14386542) (.lf 15710392 15747071))) (.lf 21089340 21089340)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_203_p5 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26471813 26471813) (.lf 29107229 29192889)) (.spT (.lf 26449124 26449124) (.lf 29078790 29164450))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_203_p6 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14380429 14380429) (.lf 15701456 15735734)) (.spT (.lf 14374345 14374345) (.lf 15693782 15735734))) (.lf 21071422 21071422)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_203_p7 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14368291 14368291) (.lf 15686153 15721725)) (.spT (.lf 14362265 14362265) (.lf 15686153 15721725))) (.lf 21053674 21053674)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_203_p8 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26426652 26426652) (.lf 29060894 29152881)) (.spT (.lf 26404393 26404393) (.lf 29032542 29124529))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_203_p9 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14356268 14356268) (.lf 15672112 15707578)) (.spT (.lf 14350300 14350300) (.lf 15672112 15699918))) (.lf 21036095 21036095)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_203_p10 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14344360 14344360) (.lf 15664452 15701232)) (.spT (.lf 14338450 14338450) (.lf 15656799 15693580))) (.lf 21018686 21018686)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_203_p11 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26382348 26382348) (.lf 29007936 29093530)) (.spT (.lf 26360514 26360514) (.lf 28993765 29065188))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_203 :
    evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14430158 14430158) (.lf 15748804 15793104)) (.spT (.lf 14423838 14423838) (.lf 15748804 15785407))) (.lf 21144130 21144130)) (.spT (.spC (.spT (.lf 14417548 14417548) (.lf 15741107 15776404)) (.spT (.lf 14411288 14411288) (.lf 15733413 15776404))) (.lf 21125694 21125694))) (.spC (.spT (.lf 26517839 26517839) (.lf 29160369 29249823)) (.spT (.lf 26494717 26494717) (.lf 29131920 29221374)))) (.spT (.spC (.spT (.spC (.spT (.lf 14405058 14405058) (.lf 15725757 15762421)) (.spT (.lf 14398857 14398857) (.lf 15725757 15762421))) (.lf 21107431 21107431)) (.spT (.spC (.spT (.lf 14392685 14392685) (.lf 15710392 15754749)) (.spT (.lf 14386542 14386542) (.lf 15710392 15747071))) (.lf 21089340 21089340))) (.spC (.spT (.lf 26471813 26471813) (.lf 29107229 29192889)) (.spT (.lf 26449124 26449124) (.lf 29078790 29164450))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14380429 14380429) (.lf 15701456 15735734)) (.spT (.lf 14374345 14374345) (.lf 15693782 15735734))) (.lf 21071422 21071422)) (.spT (.spC (.spT (.lf 14368291 14368291) (.lf 15686153 15721725)) (.spT (.lf 14362265 14362265) (.lf 15686153 15721725))) (.lf 21053674 21053674))) (.spC (.spT (.lf 26426652 26426652) (.lf 29060894 29152881)) (.spT (.lf 26404393 26404393) (.lf 29032542 29124529)))) (.spT (.spC (.spT (.spC (.spT (.lf 14356268 14356268) (.lf 15672112 15707578)) (.spT (.lf 14350300 14350300) (.lf 15672112 15699918))) (.lf 21036095 21036095)) (.spT (.spC (.spT (.lf 14344360 14344360) (.lf 15664452 15701232)) (.spT (.lf 14338450 14338450) (.lf 15656799 15693580))) (.lf 21018686 21018686))) (.spC (.spT (.lf 26382348 26382348) (.lf 29007936 29093530)) (.spT (.lf 26360514 26360514) (.lf 28993765 29065188)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩) (by decide +kernel) c4_B0a_sub_203_p0 c4_B0a_sub_203_p1) c4_B0a_sub_203_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩) (by decide +kernel) c4_B0a_sub_203_p3 c4_B0a_sub_203_p4) c4_B0a_sub_203_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩) (by decide +kernel) c4_B0a_sub_203_p6 c4_B0a_sub_203_p7) c4_B0a_sub_203_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩) (by decide +kernel) c4_B0a_sub_203_p9 c4_B0a_sub_203_p10) c4_B0a_sub_203_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14900562 14900562) (.lf 16263884 16311349)) (.spT (.lf 14892145 14892145) (.lf 16255939 16303403))) (.lf 21832014 21832014)) (.spT (.spC (.spT (.lf 14883765 14883765) (.lf 16240056 16287536)) (.spT (.lf 14875421 14875421) (.lf 16240056 16287536))) (.lf 21807451 21807451))) (.spC (.spT (.lf 27380547 27380547) (.lf 30084673 30216021)) (.spT (.lf 27349741 27349741) (.lf 30055322 30171995)))) (.spT (.spC (.spT (.spC (.spT (.lf 14867113 14867113) (.lf 16224220 16273110)) (.spT (.lf 14858841 14858841) (.lf 16216294 16265185))) (.lf 21783098 21783098)) (.spT (.spC (.spT (.lf 14850604 14850604) (.lf 16208369 16255918)) (.spT (.lf 14842403 14842403) (.lf 16192525 16240074))) (.lf 21758955 21758955))) (.spC (.spT (.lf 27319199 27319199) (.lf 30029849 30142602)) (.spT (.lf 27288919 27288919) (.lf 29985838 30113262))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14834237 14834237) (.lf 16184641 16240173)) (.spT (.lf 14826107 14826107) (.lf 16184641 16232263))) (.lf 21735019 21735019)) (.spT (.spC (.spT (.lf 14818012 14818012) (.lf 16168828 16224368)) (.spT (.lf 14809951 14809951) (.lf 16168828 16216465))) (.lf 21711290 21711290))) (.spC (.spT (.lf 27258901 27258901) (.lf 29967334 30083861)) (.spT (.lf 27229141 27229141) (.lf 29923500 30040027)))) (.spT (.spC (.spT (.spC (.spT (.lf 14801926 14801926) (.lf 16153061 16200753)) (.spT (.lf 14793935 14793935) (.lf 16153061 16200753))) (.lf 21687767 21687767)) (.spT (.spC (.spT (.lf 14785980 14785980) (.lf 16137279 16184986)) (.spT (.lf 14778059 14778059) (.lf 16137279 16184986))) (.lf 21664447 21664447))) (.spC (.spT (.lf 27199639 27199639) (.lf 29894278 30010741)) (.spT (.lf 27170392 27170392) (.lf 29865113 29981575)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14770172 14770172) (.lf 16120833 16176483)) (.spT (.lf 14762320 14762320) (.lf 16112953 16160724))) (.lf 21641329 21641329)) (.spT (.spC (.spT (.lf 14754502 14754502) (.lf 16105120 16160771)) (.spT (.lf 14746718 14746718) (.lf 16097249 16145028))) (.lf 21618413 21618413))) (.spC (.spT (.lf 27141400 27141400) (.lf 29826368 29938751)) (.spT (.lf 27112660 27112660) (.lf 29797212 29909596)))) (.spT (.spC (.spT (.spC (.spT (.lf 14738968 14738968) (.lf 16082859 16130520)) (.spT (.lf 14731252 14731252) (.lf 16082859 16130520))) (.lf 21595697 21595697)) (.spT (.spC (.spT (.lf 14723570 14723570) (.lf 16067145 16114821)) (.spT (.lf 14715922 14715922) (.lf 16067145 16114821))) (.lf 21573180 21573180))) (.spC (.spT (.lf 27084170 27084170) (.lf 29764355 29880488)) (.spT (.lf 27055930 27055930) (.lf 29735316 29851449))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14708307 14708307) (.lf 16051477 16097878)) (.spT (.lf 14700726 14700726) (.lf 16051477 16090033))) (.lf 21550860 21550860)) (.spT (.spC (.spT (.lf 14693178 14693178) (.lf 16035794 16090040)) (.spT (.lf 14685664 14685664) (.lf 16027957 16074365))) (.lf 21528736 21528736))) (.spC (.spT (.lf 27027938 27027938) (.lf 29706278 29822347)) (.spT (.lf 27000191 27000191) (.lf 29677296 29778874)))) (.spT (.spC (.spT (.spC (.spT (.lf 14678183 14678183) (.lf 16020157 16074460)) (.spT (.lf 14670735 14670735) (.lf 16012327 16058800))) (.lf 21506807 21506807)) (.spT (.spC (.spT (.lf 14663320 14663320) (.lf 16004497 16052320)) (.spT (.lf 14655938 14655938) (.lf 15996679 16044502))) (.lf 21485072 21485072))) (.spC (.spT (.lf 26972689 26972689) (.lf 29648314 29749857)) (.spT (.lf 26945431 26945431) (.lf 29619389 29720931)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14648588 14648588) (.lf 15988898 16027604)) (.spT (.lf 14641272 14641272) (.lf 15981083 16027604))) (.lf 21463530 21463530)) (.spT (.spC (.spT (.lf 14633988 14633988) (.lf 15973269 16021137)) (.spT (.lf 14626736 14626736) (.lf 15965465 16013334))) (.lf 21442179 21442179))) (.spC (.spT (.lf 26918413 26918413) (.lf 29590463 29691946)) (.spT (.lf 26891636 26891636) (.lf 29561594 29663078)))) (.spT (.spC (.spT (.spC (.spT (.lf 14619517 14619517) (.lf 15956385 16009616)) (.spT (.lf 14612330 14612330) (.lf 15956385 15994019))) (.lf 21421018 21421018)) (.spT (.spC (.spT (.lf 14605176 14605176) (.lf 15940833 15994064)) (.spT (.lf 14598053 14598053) (.lf 15940833 15978482))) (.lf 21400047 21400047))) (.spC (.spT (.lf 26865097 26865097) (.lf 29532725 29636804)) (.spT (.lf 26838796 26838796) (.lf 29503913 29607992))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14590963 14590963) (.lf 15926563 15971883)) (.spT (.lf 14583904 14583904) (.lf 15918783 15964102))) (.lf 21379263 21379263)) (.spT (.spC (.spT (.lf 14576877 14576877) (.lf 15911002 15962779)) (.spT (.lf 14569882 14569882) (.lf 15903226 15947226))) (.lf 21358667 21358667))) (.spC (.spT (.lf 26812730 26812730) (.lf 29475101 29579115)) (.spT (.lf 26786899 26786899) (.lf 29446344 29550359)))) (.spT (.spC (.spT (.spC (.spT (.lf 14562919 14562919) (.lf 15895487 15940857)) (.spT (.lf 14555987 14555987) (.lf 15887722 15933092))) (.lf 21338256 21338256)) (.spT (.spC (.spT (.lf 14549087 14549087) (.lf 15879956 15931771)) (.spT (.lf 14542218 14542218) (.lf 15879956 15916248))) (.lf 21318029 21318029))) (.spC (.spT (.lf 26761301 26761301) (.lf 29417588 29521539)) (.spT (.lf 26735934 26735934) (.lf 29388888 29492839)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14535380 14535380) (.lf 15864623 15916487)) (.spT (.lf 14528574 14528574) (.lf 15864623 15900979))) (.lf 21297987 21297987)) (.spT (.spC (.spT (.lf 14521798 14521798) (.lf 15849123 15900987)) (.spT (.lf 14515054 14515054) (.lf 15849123 15885494))) (.lf 21278127 21278127))) (.spC (.spT (.lf 26710798 26710798) (.lf 29360468 29464368)) (.spT (.lf 26685890 26685890) (.lf 29346146 29435723)))) (.spT (.spC (.spT (.spC (.spT (.lf 14508340 14508340) (.lf 15840119 15878018)) (.spT (.lf 14501658 14501658) (.lf 15832381 15870280))) (.lf 21258448 21258448)) (.spT (.spC (.spT (.lf 14495006 14495006) (.lf 15824662 15862568)) (.spT (.lf 14488384 14488384) (.lf 15824662 15862568))) (.lf 21238950 21238950))) (.spC (.spT (.lf 26661210 26661210) (.lf 29306964 29407052)) (.spT (.lf 26636757 26636757) (.lf 29292640 29378404))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14481794 14481794) (.lf 15810477 15848275)) (.spT (.lf 14475233 14475233) (.lf 15802754 15840551))) (.lf 21219631 21219631)) (.spT (.spC (.spT (.lf 14468703 14468703) (.lf 15795030 15831521)) (.spT (.lf 14462204 14462204) (.lf 15795030 15831521))) (.lf 21200491 21200491))) (.spC (.spT (.lf 26612528 26612528) (.lf 29260262 29349777)) (.spT (.lf 26588523 26588523) (.lf 29231715 29321231)))) (.spT (.spC (.spT (.spC (.spT (.lf 14455734 14455734) (.lf 15779628 15816172)) (.spT (.lf 14449295 14449295) (.lf 15779628 15816172))) (.lf 21181528 21181528)) (.spT (.spC (.spT (.lf 14442886 14442886) (.lf 15764210 15800770)) (.spT (.lf 14436507 14436507) (.lf 15764210 15800770))) (.lf 21162741 21162741))) (.spC (.spT (.lf 26564741 26564741) (.lf 29203169 29292649)) (.spT (.lf 26541180 26541180) (.lf 29188923 29278403)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14430158 14430158) (.lf 15748804 15793104)) (.spT (.lf 14423838 14423838) (.lf 15748804 15785407))) (.lf 21144130 21144130)) (.spT (.spC (.spT (.lf 14417548 14417548) (.lf 15741107 15776404)) (.spT (.lf 14411288 14411288) (.lf 15733413 15776404))) (.lf 21125694 21125694))) (.spC (.spT (.lf 26517839 26517839) (.lf 29160369 29249823)) (.spT (.lf 26494717 26494717) (.lf 29131920 29221374)))) (.spT (.spC (.spT (.spC (.spT (.lf 14405058 14405058) (.lf 15725757 15762421)) (.spT (.lf 14398857 14398857) (.lf 15725757 15762421))) (.lf 21107431 21107431)) (.spT (.spC (.spT (.lf 14392685 14392685) (.lf 15710392 15754749)) (.spT (.lf 14386542 14386542) (.lf 15710392 15747071))) (.lf 21089340 21089340))) (.spC (.spT (.lf 26471813 26471813) (.lf 29107229 29192889)) (.spT (.lf 26449124 26449124) (.lf 29078790 29164450))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14380429 14380429) (.lf 15701456 15735734)) (.spT (.lf 14374345 14374345) (.lf 15693782 15735734))) (.lf 21071422 21071422)) (.spT (.spC (.spT (.lf 14368291 14368291) (.lf 15686153 15721725)) (.spT (.lf 14362265 14362265) (.lf 15686153 15721725))) (.lf 21053674 21053674))) (.spC (.spT (.lf 26426652 26426652) (.lf 29060894 29152881)) (.spT (.lf 26404393 26404393) (.lf 29032542 29124529)))) (.spT (.spC (.spT (.spC (.spT (.lf 14356268 14356268) (.lf 15672112 15707578)) (.spT (.lf 14350300 14350300) (.lf 15672112 15699918))) (.lf 21036095 21036095)) (.spT (.spC (.spT (.lf 14344360 14344360) (.lf 15664452 15701232)) (.spT (.lf 14338450 14338450) (.lf 15656799 15693580))) (.lf 21018686 21018686))) (.spC (.spT (.lf 26382348 26382348) (.lf 29007936 29093530)) (.spT (.lf 26360514 26360514) (.lf 28993765 29065188)))))) = true) :=
  ⟨c4_B0a_sub_199, c4_B0a_sub_200, c4_B0a_sub_201, c4_B0a_sub_202, c4_B0a_sub_203⟩
