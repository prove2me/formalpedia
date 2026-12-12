-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:42:00.36309+00:00
-- url     : https://prove2.me/submissions/bb0e4468-e8ff-450c-9850-045021d28a11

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

private theorem c4_B0c_sub_46_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9367244 9367244) (.lf 10435146 10721486)) (.spT (.lf 9353328 9353328) (.lf 10424951 10711291))) (.lf 15431775 15431775)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_46_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9339468 9339468) (.lf 10410159 10700527)) (.spT (.lf 9325665 9325665) (.lf 10394925 10680215))) (.lf 15200004 15605216)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_46_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20288971 20288971) (.lf 22379750 23056511)) (.spT (.lf 20268424 20268424) (.lf 22368817 23034645))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_46_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9311918 9311918) (.lf 10384778 10670522)) (.spT (.lf 9298226 9298226) (.lf 10369574 10655317))) (.lf 15170345 15600728)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_46_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9284590 9284590) (.lf 10359477 10645356)) (.spT (.lf 9271008 9271008) (.lf 10349360 10630181))) (.lf 15140774 15571010)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_46_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20248089 20248089) (.lf 22346994 23012533)) (.spT (.lf 20227963 20227963) (.lf 22325170 22990710))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_46_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9257482 9257482) (.lf 10334182 10618244)) (.spT (.lf 9244009 9244009) (.lf 10319037 10603098))) (.lf 15111184 15539320)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_46_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9230591 9230591) (.lf 10309304 10589685)) (.spT (.lf 9217226 9217226) (.lf 10294232 10574613))) (.spC (.lf 15123896 15533267) (.lf 15094357 15525882))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_46_p8 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20208043 20208043) (.lf 22303320 22970823)) (.spT (.lf 20188327 20188327) (.lf 22292435 22959938))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_46_p9 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9203915 9203915) (.lf 10279184 10563816)) (.spT (.lf 9190657 9190657) (.lf 10269151 10548766))) (.spC (.lf 15101788 15505189) (.lf 15072293 15497815))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_46_p10 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9177451 9177451) (.lf 10254081 10533842)) (.spT (.lf 9164298 9164298) (.lf 10244067 10523828))) (.spC (.lf 15072264 15475568) (.lf 15050185 15475568))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_46_p11 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20168813 20168813) (.lf 22270665 22940846)) (.spT (.lf 20149497 20149497) (.lf 22259807 22929987))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_46 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9367244 9367244) (.lf 10435146 10721486)) (.spT (.lf 9353328 9353328) (.lf 10424951 10711291))) (.lf 15431775 15431775)) (.spT (.spC (.spT (.lf 9339468 9339468) (.lf 10410159 10700527)) (.spT (.lf 9325665 9325665) (.lf 10394925 10680215))) (.lf 15200004 15605216))) (.spC (.spT (.lf 20288971 20288971) (.lf 22379750 23056511)) (.spT (.lf 20268424 20268424) (.lf 22368817 23034645)))) (.spT (.spC (.spT (.spC (.spT (.lf 9311918 9311918) (.lf 10384778 10670522)) (.spT (.lf 9298226 9298226) (.lf 10369574 10655317))) (.lf 15170345 15600728)) (.spT (.spC (.spT (.lf 9284590 9284590) (.lf 10359477 10645356)) (.spT (.lf 9271008 9271008) (.lf 10349360 10630181))) (.lf 15140774 15571010))) (.spC (.spT (.lf 20248089 20248089) (.lf 22346994 23012533)) (.spT (.lf 20227963 20227963) (.lf 22325170 22990710))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9257482 9257482) (.lf 10334182 10618244)) (.spT (.lf 9244009 9244009) (.lf 10319037 10603098))) (.lf 15111184 15539320)) (.spT (.spC (.spT (.lf 9230591 9230591) (.lf 10309304 10589685)) (.spT (.lf 9217226 9217226) (.lf 10294232 10574613))) (.spC (.lf 15123896 15533267) (.lf 15094357 15525882)))) (.spC (.spT (.lf 20208043 20208043) (.lf 22303320 22970823)) (.spT (.lf 20188327 20188327) (.lf 22292435 22959938)))) (.spT (.spC (.spT (.spC (.spT (.lf 9203915 9203915) (.lf 10279184 10563816)) (.spT (.lf 9190657 9190657) (.lf 10269151 10548766))) (.spC (.lf 15101788 15505189) (.lf 15072293 15497815))) (.spT (.spC (.spT (.lf 9177451 9177451) (.lf 10254081 10533842)) (.spT (.lf 9164298 9164298) (.lf 10244067 10523828))) (.spC (.lf 15072264 15475568) (.lf 15050185 15475568)))) (.spC (.spT (.lf 20168813 20168813) (.lf 22270665 22940846)) (.spT (.lf 20149497 20149497) (.lf 22259807 22929987)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩) (by decide +kernel) c4_B0c_sub_46_p0 c4_B0c_sub_46_p1) c4_B0c_sub_46_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩) (by decide +kernel) c4_B0c_sub_46_p3 c4_B0c_sub_46_p4) c4_B0c_sub_46_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩) (by decide +kernel) c4_B0c_sub_46_p6 c4_B0c_sub_46_p7) c4_B0c_sub_46_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩) (by decide +kernel) c4_B0c_sub_46_p9 c4_B0c_sub_46_p10) c4_B0c_sub_46_p11)))

private theorem c4_B0c_sub_47_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9151197 9151197) (.lf 11592073 11592073)) (.spT (.lf 9138148 9138148) (.lf 11579810 11579810))) (.spC (.lf 15042854 15446413) (.spT (.lf 14021472 14021472) (.lf 15028163 15453759)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_47_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9125151 9125151) (.lf 11567598 11567598)) (.spT (.lf 9112204 9112204) (.lf 11555437 11555437))) (.spC (.lf 14964163 15416850) (.lf 14964163 15416850))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_47_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20130377 20130377) (.lf 22238046 22907962)) (.spT (.lf 20111452 20111452) (.lf 22216372 22886287))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_47_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9099309 9099309) (.lf 11543325 11543325)) (.spT (.lf 9086464 9086464) (.lf 11531264 11531264))) (.spC (.lf 14942135 15390417) (.lf 14942135 15390417))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_47_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9073669 9073669) (.lf 11519252 11519252)) (.spT (.lf 9060924 9060924) (.lf 11507289 11507289))) (.spC (.lf 14920268 15362269) (.lf 14920268 15362269))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_47_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20092718 20092718) (.lf 22194655 22868885)) (.spT (.lf 20074173 20074173) (.lf 22183839 22847253))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_47_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9048229 9048229) (.lf 11495375 11495375)) (.spT (.lf 9035584 9035584) (.lf 11483511 11483511))) (.spC (.lf 14891191 15338114) (.lf 14891191 15338114))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_47_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9022987 9022987) (.lf 11471694 11471694)) (.spT (.lf 9010439 9010439) (.lf 11459926 11459926))) (.spC (.spT (.lf 13920401 13920401) (.lf 14930679 15350437)) (.spT (.lf 13909412 13909412) (.lf 14916070 15343132)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_47_p8 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20055816 20055816) (.lf 22176027 22831282)) (.spT (.lf 20037643 20037643) (.lf 22154392 22809646))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_47_p9 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8997940 8997940) (.lf 11448205 11448205)) (.spT (.lf 8985490 8985490) (.lf 11436533 11436533))) (.spC (.spT (.lf 13898471 13898471) (.lf 14908833 15331388)) (.spT (.lf 13887576 13887576) (.lf 14894245 15316800)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_47_p10 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8973087 8973087) (.lf 11424907 11424907)) (.spT (.lf 8960732 8960732) (.lf 11413329 11413329))) (.spC (.spT (.lf 13876728 13876728) (.lf 14894245 15309368)) (.spT (.lf 13865926 13865926) (.lf 14879686 15302089)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_47_p11 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20019653 20019653) (.lf 22135464 22795204)) (.spT (.lf 20001843 20001843) (.lf 22135464 22784375))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_47 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9151197 9151197) (.lf 11592073 11592073)) (.spT (.lf 9138148 9138148) (.lf 11579810 11579810))) (.spC (.lf 15042854 15446413) (.spT (.lf 14021472 14021472) (.lf 15028163 15453759)))) (.spT (.spC (.spT (.lf 9125151 9125151) (.lf 11567598 11567598)) (.spT (.lf 9112204 9112204) (.lf 11555437 11555437))) (.spC (.lf 14964163 15416850) (.lf 14964163 15416850)))) (.spC (.spT (.lf 20130377 20130377) (.lf 22238046 22907962)) (.spT (.lf 20111452 20111452) (.lf 22216372 22886287)))) (.spT (.spC (.spT (.spC (.spT (.lf 9099309 9099309) (.lf 11543325 11543325)) (.spT (.lf 9086464 9086464) (.lf 11531264 11531264))) (.spC (.lf 14942135 15390417) (.lf 14942135 15390417))) (.spT (.spC (.spT (.lf 9073669 9073669) (.lf 11519252 11519252)) (.spT (.lf 9060924 9060924) (.lf 11507289 11507289))) (.spC (.lf 14920268 15362269) (.lf 14920268 15362269)))) (.spC (.spT (.lf 20092718 20092718) (.lf 22194655 22868885)) (.spT (.lf 20074173 20074173) (.lf 22183839 22847253))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9048229 9048229) (.lf 11495375 11495375)) (.spT (.lf 9035584 9035584) (.lf 11483511 11483511))) (.spC (.lf 14891191 15338114) (.lf 14891191 15338114))) (.spT (.spC (.spT (.lf 9022987 9022987) (.lf 11471694 11471694)) (.spT (.lf 9010439 9010439) (.lf 11459926 11459926))) (.spC (.spT (.lf 13920401 13920401) (.lf 14930679 15350437)) (.spT (.lf 13909412 13909412) (.lf 14916070 15343132))))) (.spC (.spT (.lf 20055816 20055816) (.lf 22176027 22831282)) (.spT (.lf 20037643 20037643) (.lf 22154392 22809646)))) (.spT (.spC (.spT (.spC (.spT (.lf 8997940 8997940) (.lf 11448205 11448205)) (.spT (.lf 8985490 8985490) (.lf 11436533 11436533))) (.spC (.spT (.lf 13898471 13898471) (.lf 14908833 15331388)) (.spT (.lf 13887576 13887576) (.lf 14894245 15316800)))) (.spT (.spC (.spT (.lf 8973087 8973087) (.lf 11424907 11424907)) (.spT (.lf 8960732 8960732) (.lf 11413329 11413329))) (.spC (.spT (.lf 13876728 13876728) (.lf 14894245 15309368)) (.spT (.lf 13865926 13865926) (.lf 14879686 15302089))))) (.spC (.spT (.lf 20019653 20019653) (.lf 22135464 22795204)) (.spT (.lf 20001843 20001843) (.lf 22135464 22784375)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩) (by decide +kernel) c4_B0c_sub_47_p0 c4_B0c_sub_47_p1) c4_B0c_sub_47_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩) (by decide +kernel) c4_B0c_sub_47_p3 c4_B0c_sub_47_p4) c4_B0c_sub_47_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩) (by decide +kernel) c4_B0c_sub_47_p6 c4_B0c_sub_47_p7) c4_B0c_sub_47_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩) (by decide +kernel) c4_B0c_sub_47_p9 c4_B0c_sub_47_p10) c4_B0c_sub_47_p11)))

private theorem c4_B0c_sub_48_p0 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36228783 36228783) (.lf 39913822 41456714)) (.spT (.lf 36081980 36081980) (.lf 39797115 41320556))) (.spC (.spT (.lf 35940456 35940456) (.lf 39641875 41165430)) (.spT (.lf 35803969 35803969) (.lf 39525907 41049461)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_48_p1 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35672292 35672292) (.lf 39391236 40895518)) (.spT (.lf 35545213 35545213) (.lf 39295160 40799442))) (.spC (.spT (.lf 35422530 35422530) (.lf 39180205 40665384)) (.spT (.lf 35304054 35304054) (.lf 39084690 40550767)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_48_p2 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35189605 35189605) (.lf 38971235 40437866)) (.spT (.lf 35079015 35079015) (.lf 38876183 40342814))) (.spC (.spT (.lf 34972123 34972123) (.lf 38781317 40228975)) (.spT (.lf 34868780 34868780) (.lf 38705646 40153304)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_48_p3 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34768840 34768840) (.lf 38592874 40021779)) (.spT (.lf 34672169 34672169) (.lf 38517570 39946476))) (.spC (.spT (.lf 34578638 34578638) (.lf 38442414 39852531)) (.spT (.lf 34488125 34488125) (.lf 38367404 39777521)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_48_p4 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34400514 34400514) (.lf 38276563 39686528)) (.spT (.lf 34315694 34315694) (.lf 38201877 39611842))) (.spC (.spT (.lf 34233562 34233562) (.lf 38127336 39518666)) (.spT (.lf 34154018 34154018) (.lf 38071540 39462870)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_48_p5 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34076966 34076966) (.lf 37997272 39370030)) (.spT (.lf 34002317 34002317) (.lf 37941666 39314424))) (.spC (.spT (.lf 33929984 33929984) (.lf 37867633 39240365)) (.spT (.lf 33859885 33859885) (.lf 37812190 39166441)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_48_p6 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33791943 33791943) (.lf 37757129 39111442)) (.spT (.lf 33726082 33726082) (.lf 37701875 39056187))) (.spC (.spT (.lf 33662231 33662231) (.lf 37646710 38982650)) (.spT (.lf 33600321 33600321) (.lf 37591590 38945903)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_48_p7 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33540288 33540288) (.lf 37536667 38872625)) (.spT (.lf 33482070 33482070) (.lf 37500028 38817666))) (.spC (.spT (.lf 33425606 33425606) (.lf 37445115 38762752)) (.spT (.lf 33370840 33370840) (.lf 37408565 38726203)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_48 :
    evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36228783 36228783) (.lf 39913822 41456714)) (.spT (.lf 36081980 36081980) (.lf 39797115 41320556))) (.spC (.spT (.lf 35940456 35940456) (.lf 39641875 41165430)) (.spT (.lf 35803969 35803969) (.lf 39525907 41049461)))) (.spC (.spC (.spT (.lf 35672292 35672292) (.lf 39391236 40895518)) (.spT (.lf 35545213 35545213) (.lf 39295160 40799442))) (.spC (.spT (.lf 35422530 35422530) (.lf 39180205 40665384)) (.spT (.lf 35304054 35304054) (.lf 39084690 40550767))))) (.spC (.spC (.spC (.spT (.lf 35189605 35189605) (.lf 38971235 40437866)) (.spT (.lf 35079015 35079015) (.lf 38876183 40342814))) (.spC (.spT (.lf 34972123 34972123) (.lf 38781317 40228975)) (.spT (.lf 34868780 34868780) (.lf 38705646 40153304)))) (.spC (.spC (.spT (.lf 34768840 34768840) (.lf 38592874 40021779)) (.spT (.lf 34672169 34672169) (.lf 38517570 39946476))) (.spC (.spT (.lf 34578638 34578638) (.lf 38442414 39852531)) (.spT (.lf 34488125 34488125) (.lf 38367404 39777521)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34400514 34400514) (.lf 38276563 39686528)) (.spT (.lf 34315694 34315694) (.lf 38201877 39611842))) (.spC (.spT (.lf 34233562 34233562) (.lf 38127336 39518666)) (.spT (.lf 34154018 34154018) (.lf 38071540 39462870)))) (.spC (.spC (.spT (.lf 34076966 34076966) (.lf 37997272 39370030)) (.spT (.lf 34002317 34002317) (.lf 37941666 39314424))) (.spC (.spT (.lf 33929984 33929984) (.lf 37867633 39240365)) (.spT (.lf 33859885 33859885) (.lf 37812190 39166441))))) (.spC (.spC (.spC (.spT (.lf 33791943 33791943) (.lf 37757129 39111442)) (.spT (.lf 33726082 33726082) (.lf 37701875 39056187))) (.spC (.spT (.lf 33662231 33662231) (.lf 37646710 38982650)) (.spT (.lf 33600321 33600321) (.lf 37591590 38945903)))) (.spC (.spC (.spT (.lf 33540288 33540288) (.lf 37536667 38872625)) (.spT (.lf 33482070 33482070) (.lf 37500028 38817666))) (.spC (.spT (.lf 33425606 33425606) (.lf 37445115 38762752)) (.spT (.lf 33370840 33370840) (.lf 37408565 38726203))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B0c_sub_48_p0 c4_B0c_sub_48_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B0c_sub_48_p2 c4_B0c_sub_48_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B0c_sub_48_p4 c4_B0c_sub_48_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B0c_sub_48_p6 c4_B0c_sub_48_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9367244 9367244) (.lf 10435146 10721486)) (.spT (.lf 9353328 9353328) (.lf 10424951 10711291))) (.lf 15431775 15431775)) (.spT (.spC (.spT (.lf 9339468 9339468) (.lf 10410159 10700527)) (.spT (.lf 9325665 9325665) (.lf 10394925 10680215))) (.lf 15200004 15605216))) (.spC (.spT (.lf 20288971 20288971) (.lf 22379750 23056511)) (.spT (.lf 20268424 20268424) (.lf 22368817 23034645)))) (.spT (.spC (.spT (.spC (.spT (.lf 9311918 9311918) (.lf 10384778 10670522)) (.spT (.lf 9298226 9298226) (.lf 10369574 10655317))) (.lf 15170345 15600728)) (.spT (.spC (.spT (.lf 9284590 9284590) (.lf 10359477 10645356)) (.spT (.lf 9271008 9271008) (.lf 10349360 10630181))) (.lf 15140774 15571010))) (.spC (.spT (.lf 20248089 20248089) (.lf 22346994 23012533)) (.spT (.lf 20227963 20227963) (.lf 22325170 22990710))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9257482 9257482) (.lf 10334182 10618244)) (.spT (.lf 9244009 9244009) (.lf 10319037 10603098))) (.lf 15111184 15539320)) (.spT (.spC (.spT (.lf 9230591 9230591) (.lf 10309304 10589685)) (.spT (.lf 9217226 9217226) (.lf 10294232 10574613))) (.spC (.lf 15123896 15533267) (.lf 15094357 15525882)))) (.spC (.spT (.lf 20208043 20208043) (.lf 22303320 22970823)) (.spT (.lf 20188327 20188327) (.lf 22292435 22959938)))) (.spT (.spC (.spT (.spC (.spT (.lf 9203915 9203915) (.lf 10279184 10563816)) (.spT (.lf 9190657 9190657) (.lf 10269151 10548766))) (.spC (.lf 15101788 15505189) (.lf 15072293 15497815))) (.spT (.spC (.spT (.lf 9177451 9177451) (.lf 10254081 10533842)) (.spT (.lf 9164298 9164298) (.lf 10244067 10523828))) (.spC (.lf 15072264 15475568) (.lf 15050185 15475568)))) (.spC (.spT (.lf 20168813 20168813) (.lf 22270665 22940846)) (.spT (.lf 20149497 20149497) (.lf 22259807 22929987)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9151197 9151197) (.lf 11592073 11592073)) (.spT (.lf 9138148 9138148) (.lf 11579810 11579810))) (.spC (.lf 15042854 15446413) (.spT (.lf 14021472 14021472) (.lf 15028163 15453759)))) (.spT (.spC (.spT (.lf 9125151 9125151) (.lf 11567598 11567598)) (.spT (.lf 9112204 9112204) (.lf 11555437 11555437))) (.spC (.lf 14964163 15416850) (.lf 14964163 15416850)))) (.spC (.spT (.lf 20130377 20130377) (.lf 22238046 22907962)) (.spT (.lf 20111452 20111452) (.lf 22216372 22886287)))) (.spT (.spC (.spT (.spC (.spT (.lf 9099309 9099309) (.lf 11543325 11543325)) (.spT (.lf 9086464 9086464) (.lf 11531264 11531264))) (.spC (.lf 14942135 15390417) (.lf 14942135 15390417))) (.spT (.spC (.spT (.lf 9073669 9073669) (.lf 11519252 11519252)) (.spT (.lf 9060924 9060924) (.lf 11507289 11507289))) (.spC (.lf 14920268 15362269) (.lf 14920268 15362269)))) (.spC (.spT (.lf 20092718 20092718) (.lf 22194655 22868885)) (.spT (.lf 20074173 20074173) (.lf 22183839 22847253))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9048229 9048229) (.lf 11495375 11495375)) (.spT (.lf 9035584 9035584) (.lf 11483511 11483511))) (.spC (.lf 14891191 15338114) (.lf 14891191 15338114))) (.spT (.spC (.spT (.lf 9022987 9022987) (.lf 11471694 11471694)) (.spT (.lf 9010439 9010439) (.lf 11459926 11459926))) (.spC (.spT (.lf 13920401 13920401) (.lf 14930679 15350437)) (.spT (.lf 13909412 13909412) (.lf 14916070 15343132))))) (.spC (.spT (.lf 20055816 20055816) (.lf 22176027 22831282)) (.spT (.lf 20037643 20037643) (.lf 22154392 22809646)))) (.spT (.spC (.spT (.spC (.spT (.lf 8997940 8997940) (.lf 11448205 11448205)) (.spT (.lf 8985490 8985490) (.lf 11436533 11436533))) (.spC (.spT (.lf 13898471 13898471) (.lf 14908833 15331388)) (.spT (.lf 13887576 13887576) (.lf 14894245 15316800)))) (.spT (.spC (.spT (.lf 8973087 8973087) (.lf 11424907 11424907)) (.spT (.lf 8960732 8960732) (.lf 11413329 11413329))) (.spC (.spT (.lf 13876728 13876728) (.lf 14894245 15309368)) (.spT (.lf 13865926 13865926) (.lf 14879686 15302089))))) (.spC (.spT (.lf 20019653 20019653) (.lf 22135464 22795204)) (.spT (.lf 20001843 20001843) (.lf 22135464 22784375)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36228783 36228783) (.lf 39913822 41456714)) (.spT (.lf 36081980 36081980) (.lf 39797115 41320556))) (.spC (.spT (.lf 35940456 35940456) (.lf 39641875 41165430)) (.spT (.lf 35803969 35803969) (.lf 39525907 41049461)))) (.spC (.spC (.spT (.lf 35672292 35672292) (.lf 39391236 40895518)) (.spT (.lf 35545213 35545213) (.lf 39295160 40799442))) (.spC (.spT (.lf 35422530 35422530) (.lf 39180205 40665384)) (.spT (.lf 35304054 35304054) (.lf 39084690 40550767))))) (.spC (.spC (.spC (.spT (.lf 35189605 35189605) (.lf 38971235 40437866)) (.spT (.lf 35079015 35079015) (.lf 38876183 40342814))) (.spC (.spT (.lf 34972123 34972123) (.lf 38781317 40228975)) (.spT (.lf 34868780 34868780) (.lf 38705646 40153304)))) (.spC (.spC (.spT (.lf 34768840 34768840) (.lf 38592874 40021779)) (.spT (.lf 34672169 34672169) (.lf 38517570 39946476))) (.spC (.spT (.lf 34578638 34578638) (.lf 38442414 39852531)) (.spT (.lf 34488125 34488125) (.lf 38367404 39777521)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34400514 34400514) (.lf 38276563 39686528)) (.spT (.lf 34315694 34315694) (.lf 38201877 39611842))) (.spC (.spT (.lf 34233562 34233562) (.lf 38127336 39518666)) (.spT (.lf 34154018 34154018) (.lf 38071540 39462870)))) (.spC (.spC (.spT (.lf 34076966 34076966) (.lf 37997272 39370030)) (.spT (.lf 34002317 34002317) (.lf 37941666 39314424))) (.spC (.spT (.lf 33929984 33929984) (.lf 37867633 39240365)) (.spT (.lf 33859885 33859885) (.lf 37812190 39166441))))) (.spC (.spC (.spC (.spT (.lf 33791943 33791943) (.lf 37757129 39111442)) (.spT (.lf 33726082 33726082) (.lf 37701875 39056187))) (.spC (.spT (.lf 33662231 33662231) (.lf 37646710 38982650)) (.spT (.lf 33600321 33600321) (.lf 37591590 38945903)))) (.spC (.spC (.spT (.lf 33540288 33540288) (.lf 37536667 38872625)) (.spT (.lf 33482070 33482070) (.lf 37500028 38817666))) (.spC (.spT (.lf 33425606 33425606) (.lf 37445115 38762752)) (.spT (.lf 33370840 33370840) (.lf 37408565 38726203))))))) = true) :=
  ⟨c4_B0c_sub_46, c4_B0c_sub_47, c4_B0c_sub_48⟩
