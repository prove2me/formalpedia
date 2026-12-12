-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:41:26.804655+00:00
-- url     : https://prove2.me/submissions/2f026e8f-b8b9-4dcb-a117-65b6fa25830c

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

private theorem c4_B0c_sub_43_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10109505 10109505) (.lf 11150755 11464492)) (.spT (.lf 10092395 10092395) (.lf 11129040 11442777))) (.lf 16074476 16074476)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_43_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10075363 10075363) (.lf 11112722 11426604)) (.spT (.lf 10058407 10058407) (.lf 11096467 11410349))) (.lf 16044587 16044587)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_43_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20853305 20853305) (.lf 22883238 23590868)) (.spT (.lf 20826756 20826756) (.lf 22860913 23568543))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_43_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10041528 10041528) (.lf 11074810 11390815)) (.spT (.lf 10024724 10024724) (.lf 11064005 11374608))) (.lf 16014995 16014995)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_43_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10007996 10007996) (.lf 11053137 11362720)) (.spT (.lf 9991343 9991343) (.lf 11031570 11341153))) (.lf 15985697 15985697)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_43_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20800498 20800498) (.lf 22838555 23549714)) (.spT (.lf 20774526 20774526) (.lf 22816295 23516324))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_43_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9974764 9974764) (.lf 11020894 11332634)) (.spT (.lf 9958258 9958258) (.lf 10999369 11311109))) (.lf 15956689 15956689)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_43_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9941826 9941826) (.lf 10988512 11300464)) (.spT (.lf 9925467 9925467) (.lf 10967050 11279002))) (.lf 15927966 15927966)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_43_p8 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20748838 20748838) (.lf 22794041 23504675)) (.spT (.lf 20723428 20723428) (.lf 22771846 23471383))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_43_p9 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9909180 9909180) (.lf 10957563 11266454)) (.spT (.lf 9892965 9892965) (.lf 10936141 11245032))) (.lf 15899525 15899525)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_43_p10 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9876821 9876821) (.lf 10920911 11229180)) (.spT (.lf 9860748 9860748) (.lf 10904922 11213191))) (.lf 15871362 15871362)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_43_p11 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20698294 20698294) (.lf 22757154 23454635)) (.spT (.lf 20673431 20673431) (.lf 22734887 23432368))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_43 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10109505 10109505) (.lf 11150755 11464492)) (.spT (.lf 10092395 10092395) (.lf 11129040 11442777))) (.lf 16074476 16074476)) (.spT (.spC (.spT (.lf 10075363 10075363) (.lf 11112722 11426604)) (.spT (.lf 10058407 10058407) (.lf 11096467 11410349))) (.lf 16044587 16044587))) (.spC (.spT (.lf 20853305 20853305) (.lf 22883238 23590868)) (.spT (.lf 20826756 20826756) (.lf 22860913 23568543)))) (.spT (.spC (.spT (.spC (.spT (.lf 10041528 10041528) (.lf 11074810 11390815)) (.spT (.lf 10024724 10024724) (.lf 11064005 11374608))) (.lf 16014995 16014995)) (.spT (.spC (.spT (.lf 10007996 10007996) (.lf 11053137 11362720)) (.spT (.lf 9991343 9991343) (.lf 11031570 11341153))) (.lf 15985697 15985697))) (.spC (.spT (.lf 20800498 20800498) (.lf 22838555 23549714)) (.spT (.lf 20774526 20774526) (.lf 22816295 23516324))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9974764 9974764) (.lf 11020894 11332634)) (.spT (.lf 9958258 9958258) (.lf 10999369 11311109))) (.lf 15956689 15956689)) (.spT (.spC (.spT (.lf 9941826 9941826) (.lf 10988512 11300464)) (.spT (.lf 9925467 9925467) (.lf 10967050 11279002))) (.lf 15927966 15927966))) (.spC (.spT (.lf 20748838 20748838) (.lf 22794041 23504675)) (.spT (.lf 20723428 20723428) (.lf 22771846 23471383)))) (.spT (.spC (.spT (.spC (.spT (.lf 9909180 9909180) (.lf 10957563 11266454)) (.spT (.lf 9892965 9892965) (.lf 10936141 11245032))) (.lf 15899525 15899525)) (.spT (.spC (.spT (.lf 9876821 9876821) (.lf 10920911 11229180)) (.spT (.lf 9860748 9860748) (.lf 10904922 11213191))) (.lf 15871362 15871362))) (.spC (.spT (.lf 20698294 20698294) (.lf 22757154 23454635)) (.spT (.lf 20673431 20673431) (.lf 22734887 23432368)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩) (by decide +kernel) c4_B0c_sub_43_p0 c4_B0c_sub_43_p1) c4_B0c_sub_43_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩) (by decide +kernel) c4_B0c_sub_43_p3 c4_B0c_sub_43_p4) c4_B0c_sub_43_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩) (by decide +kernel) c4_B0c_sub_43_p6 c4_B0c_sub_43_p7) c4_B0c_sub_43_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩) (by decide +kernel) c4_B0c_sub_43_p9 c4_B0c_sub_43_p10) c4_B0c_sub_43_p11)))

private theorem c4_B0c_sub_44_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9844746 9844746) (.lf 10889671 11197591)) (.spT (.lf 9828813 9828813) (.lf 10879031 11181632))) (.lf 15843474 15843474)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_44_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9812950 9812950) (.lf 10863753 11168810)) (.spT (.lf 9797156 9797156) (.lf 10847862 11152920))) (.lf 15815856 15815856)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_44_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20648836 20648836) (.lf 22703124 23402683)) (.spT (.lf 20624505 20624505) (.lf 22692022 23380479))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_44_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9781430 9781430) (.lf 10832679 11137262)) (.spT (.lf 9765773 9765773) (.lf 10816826 11121410))) (.lf 15788505 15788505)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_44_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9750183 9750183) (.lf 10801035 11104620)) (.spT (.lf 9734661 9734661) (.lf 10790487 11088799))) (.lf 15761418 15761418)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_44_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20600435 20600435) (.lf 22658814 23355559)) (.spT (.lf 20576622 20576622) (.lf 22625607 23322351))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_44_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9719205 9719205) (.lf 10770046 11071866)) (.spT (.lf 9703816 9703816) (.lf 10754293 11056113))) (.lf 15734591 15734591)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_44_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9688492 9688492) (.lf 10738565 11045798)) (.spT (.lf 9673235 9673235) (.lf 10728089 11030083))) (.lf 15708021 15708021)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_44_p8 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20553062 20553062) (.lf 22614634 23302141)) (.spT (.lf 20529753 20529753) (.lf 22592560 23280067))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_44_p9 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9658042 9658042) (.lf 10712384 11012495)) (.spT (.lf 9642914 9642914) (.lf 10696700 10996810))) (.lf 15681704 15681704)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_44_p10 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9627850 9627850) (.lf 10686218 10982464)) (.spT (.lf 9612850 9612850) (.lf 10670572 10972034))) (.lf 15655637 15655637)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_44_p11 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20506691 20506691) (.lf 22570508 23260003)) (.spT (.lf 20483872 20483872) (.lf 22548477 23237972))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_44 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9844746 9844746) (.lf 10889671 11197591)) (.spT (.lf 9828813 9828813) (.lf 10879031 11181632))) (.lf 15843474 15843474)) (.spT (.spC (.spT (.lf 9812950 9812950) (.lf 10863753 11168810)) (.spT (.lf 9797156 9797156) (.lf 10847862 11152920))) (.lf 15815856 15815856))) (.spC (.spT (.lf 20648836 20648836) (.lf 22703124 23402683)) (.spT (.lf 20624505 20624505) (.lf 22692022 23380479)))) (.spT (.spC (.spT (.spC (.spT (.lf 9781430 9781430) (.lf 10832679 11137262)) (.spT (.lf 9765773 9765773) (.lf 10816826 11121410))) (.lf 15788505 15788505)) (.spT (.spC (.spT (.lf 9750183 9750183) (.lf 10801035 11104620)) (.spT (.lf 9734661 9734661) (.lf 10790487 11088799))) (.lf 15761418 15761418))) (.spC (.spT (.lf 20600435 20600435) (.lf 22658814 23355559)) (.spT (.lf 20576622 20576622) (.lf 22625607 23322351))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9719205 9719205) (.lf 10770046 11071866)) (.spT (.lf 9703816 9703816) (.lf 10754293 11056113))) (.lf 15734591 15734591)) (.spT (.spC (.spT (.lf 9688492 9688492) (.lf 10738565 11045798)) (.spT (.lf 9673235 9673235) (.lf 10728089 11030083))) (.lf 15708021 15708021))) (.spC (.spT (.lf 20553062 20553062) (.lf 22614634 23302141)) (.spT (.lf 20529753 20529753) (.lf 22592560 23280067)))) (.spT (.spC (.spT (.spC (.spT (.lf 9658042 9658042) (.lf 10712384 11012495)) (.spT (.lf 9642914 9642914) (.lf 10696700 10996810))) (.lf 15681704 15681704)) (.spT (.spC (.spT (.lf 9627850 9627850) (.lf 10686218 10982464)) (.spT (.lf 9612850 9612850) (.lf 10670572 10972034))) (.lf 15655637 15655637))) (.spC (.spT (.lf 20506691 20506691) (.lf 22570508 23260003)) (.spT (.lf 20483872 20483872) (.lf 22548477 23237972)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩) (by decide +kernel) c4_B0c_sub_44_p0 c4_B0c_sub_44_p1) c4_B0c_sub_44_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩) (by decide +kernel) c4_B0c_sub_44_p3 c4_B0c_sub_44_p4) c4_B0c_sub_44_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩) (by decide +kernel) c4_B0c_sub_44_p6 c4_B0c_sub_44_p7) c4_B0c_sub_44_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩) (by decide +kernel) c4_B0c_sub_44_p9 c4_B0c_sub_44_p10) c4_B0c_sub_44_p11)))

private theorem c4_B0c_sub_45_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9597914 9597914) (.lf 10655468 10951227)) (.spT (.lf 9583041 9583041) (.lf 10639852 10935611))) (.lf 15629817 15629817)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_45_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9568230 9568230) (.lf 10630076 10919607)) (.spT (.lf 9553482 9553482) (.lf 10614519 10909236))) (.lf 15604241 15604241)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_45_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20461295 20461295) (.lf 22537697 23215791)) (.spT (.lf 20438955 20438955) (.lf 22515730 23193825))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_45_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9538795 9538795) (.lf 10598559 10893753)) (.spT (.lf 9524170 9524170) (.lf 10583042 10878236))) (.lf 15578905 15578905)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_45_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9509606 9509606) (.lf 10572595 10867963)) (.spT (.lf 9495103 9495103) (.lf 10557115 10852483))) (.lf 15553807 15553807)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_45_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20416849 20416849) (.lf 22504693 23182396)) (.spT (.lf 20394974 20394974) (.lf 22482780 23160483))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_45_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9480660 9480660) (.lf 10542101 10835801)) (.spT (.lf 9466277 9466277) (.lf 10531801 10820351))) (.lf 15528943 15528943)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_45_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9451954 9451954) (.lf 10516491 10802954)) (.spT (.lf 9437690 9437690) (.lf 10501071 10792674))) (.lf 15504311 15504311)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_45_p8 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20373328 20373328) (.lf 22445338 23122714)) (.spT (.lf 20351908 20351908) (.lf 22445338 23122714))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_45_p9 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9423484 9423484) (.lf 10486165 10780577)) (.spT (.lf 9409338 9409338) (.lf 10475924 10765217))) (.lf 15479907 15479907)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_45_p10 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9395249 9395249) (.lf 10460673 10750092)) (.spT (.lf 9381218 9381218) (.lf 10450453 10739872))) (.lf 15455729 15455729)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_45_p11 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20330710 20330710) (.lf 22412523 23089509)) (.spT (.lf 20309732 20309732) (.lf 22390593 23067579))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_45 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9597914 9597914) (.lf 10655468 10951227)) (.spT (.lf 9583041 9583041) (.lf 10639852 10935611))) (.lf 15629817 15629817)) (.spT (.spC (.spT (.lf 9568230 9568230) (.lf 10630076 10919607)) (.spT (.lf 9553482 9553482) (.lf 10614519 10909236))) (.lf 15604241 15604241))) (.spC (.spT (.lf 20461295 20461295) (.lf 22537697 23215791)) (.spT (.lf 20438955 20438955) (.lf 22515730 23193825)))) (.spT (.spC (.spT (.spC (.spT (.lf 9538795 9538795) (.lf 10598559 10893753)) (.spT (.lf 9524170 9524170) (.lf 10583042 10878236))) (.lf 15578905 15578905)) (.spT (.spC (.spT (.lf 9509606 9509606) (.lf 10572595 10867963)) (.spT (.lf 9495103 9495103) (.lf 10557115 10852483))) (.lf 15553807 15553807))) (.spC (.spT (.lf 20416849 20416849) (.lf 22504693 23182396)) (.spT (.lf 20394974 20394974) (.lf 22482780 23160483))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9480660 9480660) (.lf 10542101 10835801)) (.spT (.lf 9466277 9466277) (.lf 10531801 10820351))) (.lf 15528943 15528943)) (.spT (.spC (.spT (.lf 9451954 9451954) (.lf 10516491 10802954)) (.spT (.lf 9437690 9437690) (.lf 10501071 10792674))) (.lf 15504311 15504311))) (.spC (.spT (.lf 20373328 20373328) (.lf 22445338 23122714)) (.spT (.lf 20351908 20351908) (.lf 22445338 23122714)))) (.spT (.spC (.spT (.spC (.spT (.lf 9423484 9423484) (.lf 10486165 10780577)) (.spT (.lf 9409338 9409338) (.lf 10475924 10765217))) (.lf 15479907 15479907)) (.spT (.spC (.spT (.lf 9395249 9395249) (.lf 10460673 10750092)) (.spT (.lf 9381218 9381218) (.lf 10450453 10739872))) (.lf 15455729 15455729))) (.spC (.spT (.lf 20330710 20330710) (.lf 22412523 23089509)) (.spT (.lf 20309732 20309732) (.lf 22390593 23067579)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩) (by decide +kernel) c4_B0c_sub_45_p0 c4_B0c_sub_45_p1) c4_B0c_sub_45_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩) (by decide +kernel) c4_B0c_sub_45_p3 c4_B0c_sub_45_p4) c4_B0c_sub_45_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩) (by decide +kernel) c4_B0c_sub_45_p6 c4_B0c_sub_45_p7) c4_B0c_sub_45_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩) (by decide +kernel) c4_B0c_sub_45_p9 c4_B0c_sub_45_p10) c4_B0c_sub_45_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10109505 10109505) (.lf 11150755 11464492)) (.spT (.lf 10092395 10092395) (.lf 11129040 11442777))) (.lf 16074476 16074476)) (.spT (.spC (.spT (.lf 10075363 10075363) (.lf 11112722 11426604)) (.spT (.lf 10058407 10058407) (.lf 11096467 11410349))) (.lf 16044587 16044587))) (.spC (.spT (.lf 20853305 20853305) (.lf 22883238 23590868)) (.spT (.lf 20826756 20826756) (.lf 22860913 23568543)))) (.spT (.spC (.spT (.spC (.spT (.lf 10041528 10041528) (.lf 11074810 11390815)) (.spT (.lf 10024724 10024724) (.lf 11064005 11374608))) (.lf 16014995 16014995)) (.spT (.spC (.spT (.lf 10007996 10007996) (.lf 11053137 11362720)) (.spT (.lf 9991343 9991343) (.lf 11031570 11341153))) (.lf 15985697 15985697))) (.spC (.spT (.lf 20800498 20800498) (.lf 22838555 23549714)) (.spT (.lf 20774526 20774526) (.lf 22816295 23516324))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9974764 9974764) (.lf 11020894 11332634)) (.spT (.lf 9958258 9958258) (.lf 10999369 11311109))) (.lf 15956689 15956689)) (.spT (.spC (.spT (.lf 9941826 9941826) (.lf 10988512 11300464)) (.spT (.lf 9925467 9925467) (.lf 10967050 11279002))) (.lf 15927966 15927966))) (.spC (.spT (.lf 20748838 20748838) (.lf 22794041 23504675)) (.spT (.lf 20723428 20723428) (.lf 22771846 23471383)))) (.spT (.spC (.spT (.spC (.spT (.lf 9909180 9909180) (.lf 10957563 11266454)) (.spT (.lf 9892965 9892965) (.lf 10936141 11245032))) (.lf 15899525 15899525)) (.spT (.spC (.spT (.lf 9876821 9876821) (.lf 10920911 11229180)) (.spT (.lf 9860748 9860748) (.lf 10904922 11213191))) (.lf 15871362 15871362))) (.spC (.spT (.lf 20698294 20698294) (.lf 22757154 23454635)) (.spT (.lf 20673431 20673431) (.lf 22734887 23432368)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9844746 9844746) (.lf 10889671 11197591)) (.spT (.lf 9828813 9828813) (.lf 10879031 11181632))) (.lf 15843474 15843474)) (.spT (.spC (.spT (.lf 9812950 9812950) (.lf 10863753 11168810)) (.spT (.lf 9797156 9797156) (.lf 10847862 11152920))) (.lf 15815856 15815856))) (.spC (.spT (.lf 20648836 20648836) (.lf 22703124 23402683)) (.spT (.lf 20624505 20624505) (.lf 22692022 23380479)))) (.spT (.spC (.spT (.spC (.spT (.lf 9781430 9781430) (.lf 10832679 11137262)) (.spT (.lf 9765773 9765773) (.lf 10816826 11121410))) (.lf 15788505 15788505)) (.spT (.spC (.spT (.lf 9750183 9750183) (.lf 10801035 11104620)) (.spT (.lf 9734661 9734661) (.lf 10790487 11088799))) (.lf 15761418 15761418))) (.spC (.spT (.lf 20600435 20600435) (.lf 22658814 23355559)) (.spT (.lf 20576622 20576622) (.lf 22625607 23322351))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9719205 9719205) (.lf 10770046 11071866)) (.spT (.lf 9703816 9703816) (.lf 10754293 11056113))) (.lf 15734591 15734591)) (.spT (.spC (.spT (.lf 9688492 9688492) (.lf 10738565 11045798)) (.spT (.lf 9673235 9673235) (.lf 10728089 11030083))) (.lf 15708021 15708021))) (.spC (.spT (.lf 20553062 20553062) (.lf 22614634 23302141)) (.spT (.lf 20529753 20529753) (.lf 22592560 23280067)))) (.spT (.spC (.spT (.spC (.spT (.lf 9658042 9658042) (.lf 10712384 11012495)) (.spT (.lf 9642914 9642914) (.lf 10696700 10996810))) (.lf 15681704 15681704)) (.spT (.spC (.spT (.lf 9627850 9627850) (.lf 10686218 10982464)) (.spT (.lf 9612850 9612850) (.lf 10670572 10972034))) (.lf 15655637 15655637))) (.spC (.spT (.lf 20506691 20506691) (.lf 22570508 23260003)) (.spT (.lf 20483872 20483872) (.lf 22548477 23237972)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9597914 9597914) (.lf 10655468 10951227)) (.spT (.lf 9583041 9583041) (.lf 10639852 10935611))) (.lf 15629817 15629817)) (.spT (.spC (.spT (.lf 9568230 9568230) (.lf 10630076 10919607)) (.spT (.lf 9553482 9553482) (.lf 10614519 10909236))) (.lf 15604241 15604241))) (.spC (.spT (.lf 20461295 20461295) (.lf 22537697 23215791)) (.spT (.lf 20438955 20438955) (.lf 22515730 23193825)))) (.spT (.spC (.spT (.spC (.spT (.lf 9538795 9538795) (.lf 10598559 10893753)) (.spT (.lf 9524170 9524170) (.lf 10583042 10878236))) (.lf 15578905 15578905)) (.spT (.spC (.spT (.lf 9509606 9509606) (.lf 10572595 10867963)) (.spT (.lf 9495103 9495103) (.lf 10557115 10852483))) (.lf 15553807 15553807))) (.spC (.spT (.lf 20416849 20416849) (.lf 22504693 23182396)) (.spT (.lf 20394974 20394974) (.lf 22482780 23160483))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9480660 9480660) (.lf 10542101 10835801)) (.spT (.lf 9466277 9466277) (.lf 10531801 10820351))) (.lf 15528943 15528943)) (.spT (.spC (.spT (.lf 9451954 9451954) (.lf 10516491 10802954)) (.spT (.lf 9437690 9437690) (.lf 10501071 10792674))) (.lf 15504311 15504311))) (.spC (.spT (.lf 20373328 20373328) (.lf 22445338 23122714)) (.spT (.lf 20351908 20351908) (.lf 22445338 23122714)))) (.spT (.spC (.spT (.spC (.spT (.lf 9423484 9423484) (.lf 10486165 10780577)) (.spT (.lf 9409338 9409338) (.lf 10475924 10765217))) (.lf 15479907 15479907)) (.spT (.spC (.spT (.lf 9395249 9395249) (.lf 10460673 10750092)) (.spT (.lf 9381218 9381218) (.lf 10450453 10739872))) (.lf 15455729 15455729))) (.spC (.spT (.lf 20330710 20330710) (.lf 22412523 23089509)) (.spT (.lf 20309732 20309732) (.lf 22390593 23067579)))))) = true) :=
  ⟨c4_B0c_sub_43, c4_B0c_sub_44, c4_B0c_sub_45⟩
