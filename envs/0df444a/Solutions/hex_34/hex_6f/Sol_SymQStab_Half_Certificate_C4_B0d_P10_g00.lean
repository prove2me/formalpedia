-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P10_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:17:30.05604+00:00
-- url     : https://prove2.me/submissions/80696929-c428-4ebd-b29b-6a137af4a642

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_173_p0 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14650597 14650597) (.lf 15906926 16085266)) (.spT (.lf 14644181 14644181) (.lf 15906926 16085266))) (.lf 21467134 21467134)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_173_p1 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14637795 14637795) (.lf 15891422 16069807)) (.spT (.lf 14631439 14631439) (.lf 15891422 16069807))) (.lf 21448416 21448416)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_173_p2 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26922934 26922934) (.lf 29436185 29794764)) (.spT (.lf 26899458 26899458) (.lf 29421805 29766003))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_173_p3 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14625114 14625114) (.lf 15878899 16056509)) (.spT (.lf 14618818 14618818) (.lf 15878899 16056509))) (.lf 21429874 21429874)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_173_p4 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14612552 14612552) (.lf 15863422 16041058)) (.spT (.lf 14606316 14606316) (.lf 15863422 16041058))) (.lf 21411507 21411507)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_173_p5 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26876204 26876204) (.lf 29378748 29744070)) (.spT (.lf 26853169 26853169) (.lf 29378748 29715352))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_173_p6 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14600109 14600109) (.lf 15844941 16027315)) (.spT (.lf 14593932 14593932) (.lf 15844941 16027315))) (.lf 21393315 21393315)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_173_p7 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14587785 14587785) (.lf 15844911 16011901)) (.spT (.lf 14581667 14581667) (.lf 15829497 16011901))) (.lf 21375296 21375296)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_173_p8 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26830353 26830353) (.lf 29335692 29682349)) (.spT (.lf 26807755 26807755) (.lf 29335692 29668011))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_173_p9 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14575578 14575578) (.lf 15829422 15996564)) (.spT (.lf 14569519 14569519) (.lf 15829422 15996564))) (.lf 21357449 21357449)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_173_p10 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14563489 14563489) (.lf 15813994 15981180)) (.spT (.lf 14557488 14557488) (.lf 15813994 15981180))) (.lf 21339774 21339774)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_173_p11 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26785372 26785372) (.lf 29307072 29639264)) (.spT (.lf 26763205 26763205) (.lf 29278452 29610644))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_173 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14650597 14650597) (.lf 15906926 16085266)) (.spT (.lf 14644181 14644181) (.lf 15906926 16085266))) (.lf 21467134 21467134)) (.spT (.spC (.spT (.lf 14637795 14637795) (.lf 15891422 16069807)) (.spT (.lf 14631439 14631439) (.lf 15891422 16069807))) (.lf 21448416 21448416))) (.spC (.spT (.lf 26922934 26922934) (.lf 29436185 29794764)) (.spT (.lf 26899458 26899458) (.lf 29421805 29766003)))) (.spT (.spC (.spT (.spC (.spT (.lf 14625114 14625114) (.lf 15878899 16056509)) (.spT (.lf 14618818 14618818) (.lf 15878899 16056509))) (.lf 21429874 21429874)) (.spT (.spC (.spT (.lf 14612552 14612552) (.lf 15863422 16041058)) (.spT (.lf 14606316 14606316) (.lf 15863422 16041058))) (.lf 21411507 21411507))) (.spC (.spT (.lf 26876204 26876204) (.lf 29378748 29744070)) (.spT (.lf 26853169 26853169) (.lf 29378748 29715352))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14600109 14600109) (.lf 15844941 16027315)) (.spT (.lf 14593932 14593932) (.lf 15844941 16027315))) (.lf 21393315 21393315)) (.spT (.spC (.spT (.lf 14587785 14587785) (.lf 15844911 16011901)) (.spT (.lf 14581667 14581667) (.lf 15829497 16011901))) (.lf 21375296 21375296))) (.spC (.spT (.lf 26830353 26830353) (.lf 29335692 29682349)) (.spT (.lf 26807755 26807755) (.lf 29335692 29668011)))) (.spT (.spC (.spT (.spC (.spT (.lf 14575578 14575578) (.lf 15829422 15996564)) (.spT (.lf 14569519 14569519) (.lf 15829422 15996564))) (.lf 21357449 21357449)) (.spT (.spC (.spT (.lf 14563489 14563489) (.lf 15813994 15981180)) (.spT (.lf 14557488 14557488) (.lf 15813994 15981180))) (.lf 21339774 21339774))) (.spC (.spT (.lf 26785372 26785372) (.lf 29307072 29639264)) (.spT (.lf 26763205 26763205) (.lf 29278452 29610644)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236835378278017217191345127424, 0, true⟩) (by decide +kernel) c4_B0d_sub_173_p0 c4_B0d_sub_173_p1) c4_B0d_sub_173_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236990120782927889725707517952, 0, true⟩) (by decide +kernel) c4_B0d_sub_173_p3 c4_B0d_sub_173_p4) c4_B0d_sub_173_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237144863287838562260069908480, 0, true⟩) (by decide +kernel) c4_B0d_sub_173_p6 c4_B0d_sub_173_p7) c4_B0d_sub_173_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237299605792749234794432299008, 0, true⟩) (by decide +kernel) c4_B0d_sub_173_p9 c4_B0d_sub_173_p10) c4_B0d_sub_173_p11)))

private theorem c4_B0d_sub_174_p0 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 43112920 43112920) (.lf 54710619 54710619)) (.spT (.lf 42998434 42998434) (.lf 54565335 54565335))) (.spC (.spT (.lf 42885845 42885845) (.lf 54422460 54422460)) (.spT (.lf 42775126 42775126) (.lf 54281956 54281956)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_174_p1 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42666249 42666249) (.lf 54143791 54143791)) (.spT (.lf 42559187 42559187) (.lf 54007928 54007928))) (.spC (.spT (.lf 42453913 42453913) (.lf 53874335 53874335)) (.spT (.lf 42350403 42350403) (.lf 53742979 53742979)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_174_p2 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42248630 42248630) (.lf 53613829 53613829)) (.spT (.lf 42148571 42148571) (.lf 53486853 53486853))) (.spC (.spT (.lf 42050202 42050202) (.lf 53362022 53362022)) (.spT (.lf 41953500 41953500) (.lf 53239306 53239306)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_174_p3 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41858442 41858442) (.lf 53118677 53118677)) (.spT (.lf 41765006 41765006) (.lf 53000106 53000106))) (.spC (.spT (.lf 41673171 41673171) (.lf 52883566 52883566)) (.spT (.lf 41582915 41582915) (.lf 52769031 52769031)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_174_p4 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41494219 41494219) (.lf 52656475 52656475)) (.spT (.lf 41407062 41407062) (.lf 52545872 52545872))) (.spC (.spT (.lf 41321425 41321425) (.lf 52437199 52437199)) (.spT (.lf 41237289 41237289) (.lf 52330429 52330429)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_174_p5 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41154636 41154636) (.lf 52225542 52225542)) (.spT (.lf 41073447 41073447) (.lf 52122512 52122512))) (.spC (.spT (.lf 40993705 40993705) (.lf 52021319 52021319)) (.spT (.lf 40915393 40915393) (.lf 51921940 51921940)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_174_p6 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40838493 40838493) (.lf 51824355 51824355)) (.spT (.lf 40762991 40762991) (.lf 51728541 51728541))) (.spC (.spT (.lf 40688869 40688869) (.lf 51634480 51634480)) (.spT (.lf 40616112 40616112) (.lf 51542152 51542152)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_174_p7 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40544706 40544706) (.lf 51451536 51451536)) (.spT (.lf 40474635 40474635) (.lf 51362615 51362615))) (.spC (.spT (.lf 40405884 40405884) (.lf 51275371 51275371)) (.spT (.lf 40338441 40338441) (.lf 51189784 51189784)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_174 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43112920 43112920) (.lf 54710619 54710619)) (.spT (.lf 42998434 42998434) (.lf 54565335 54565335))) (.spC (.spT (.lf 42885845 42885845) (.lf 54422460 54422460)) (.spT (.lf 42775126 42775126) (.lf 54281956 54281956)))) (.spC (.spC (.spT (.lf 42666249 42666249) (.lf 54143791 54143791)) (.spT (.lf 42559187 42559187) (.lf 54007928 54007928))) (.spC (.spT (.lf 42453913 42453913) (.lf 53874335 53874335)) (.spT (.lf 42350403 42350403) (.lf 53742979 53742979))))) (.spC (.spC (.spC (.spT (.lf 42248630 42248630) (.lf 53613829 53613829)) (.spT (.lf 42148571 42148571) (.lf 53486853 53486853))) (.spC (.spT (.lf 42050202 42050202) (.lf 53362022 53362022)) (.spT (.lf 41953500 41953500) (.lf 53239306 53239306)))) (.spC (.spC (.spT (.lf 41858442 41858442) (.lf 53118677 53118677)) (.spT (.lf 41765006 41765006) (.lf 53000106 53000106))) (.spC (.spT (.lf 41673171 41673171) (.lf 52883566 52883566)) (.spT (.lf 41582915 41582915) (.lf 52769031 52769031)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41494219 41494219) (.lf 52656475 52656475)) (.spT (.lf 41407062 41407062) (.lf 52545872 52545872))) (.spC (.spT (.lf 41321425 41321425) (.lf 52437199 52437199)) (.spT (.lf 41237289 41237289) (.lf 52330429 52330429)))) (.spC (.spC (.spT (.lf 41154636 41154636) (.lf 52225542 52225542)) (.spT (.lf 41073447 41073447) (.lf 52122512 52122512))) (.spC (.spT (.lf 40993705 40993705) (.lf 52021319 52021319)) (.spT (.lf 40915393 40915393) (.lf 51921940 51921940))))) (.spC (.spC (.spC (.spT (.lf 40838493 40838493) (.lf 51824355 51824355)) (.spT (.lf 40762991 40762991) (.lf 51728541 51728541))) (.spC (.spT (.lf 40688869 40688869) (.lf 51634480 51634480)) (.spT (.lf 40616112 40616112) (.lf 51542152 51542152)))) (.spC (.spC (.spT (.lf 40544706 40544706) (.lf 51451536 51451536)) (.spT (.lf 40474635 40474635) (.lf 51362615 51362615))) (.spC (.spT (.lf 40405884 40405884) (.lf 51275371 51275371)) (.spT (.lf 40338441 40338441) (.lf 51189784 51189784))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B0d_sub_174_p0 c4_B0d_sub_174_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B0d_sub_174_p2 c4_B0d_sub_174_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B0d_sub_174_p4 c4_B0d_sub_174_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B0d_sub_174_p6 c4_B0d_sub_174_p7)))

private theorem c4_B0d_sub_175_p0 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 66308318 66308318) (.lf 71301518 72691036)) (.spT (.lf 66132237 66132237) (.lf 71162529 72517299))) (.lf 95175500 95175500)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p1 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 65959074 65959074) (.lf 70954383 72299325)) (.spT (.lf 65788786 65788786) (.lf 70781492 72126434))) (.lf 94677723 94677723)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p2 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 65621332 65621332) (.lf 70607923 71932610)) (.spT (.lf 65456669 65456669) (.lf 70435877 71726154))) (.lf 94196355 94196355)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p3 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 65294756 65294756) (.lf 70264165 71538050)) (.spT (.lf 65135555 65135555) (.lf 70092956 71366841))) (.lf 93730919 93730919)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p4 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64979027 64979027) (.lf 69943925 71191519)) (.spT (.lf 64825135 64825135) (.lf 69807316 70986606))) (.lf 93280962 93280962)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p5 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64673842 64673842) (.lf 69649115 70840337)) (.spT (.lf 64525113 64525113) (.lf 69479404 70670627))) (.lf 92846053 92846053)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p6 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64378912 64378912) (.lf 69310615 70491290)) (.spT (.lf 64235206 64235206) (.lf 69175375 70356050))) (.lf 92425782 92425782)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p7 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 64093962 64093962) (.lf 69040579 70154618)) (.spT (.lf 63955147 63955147) (.lf 68872270 69986309))) (.lf 92019761 92019761)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p8 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63818731 63818731) (.lf 68741019 69850214)) (.spT (.lf 63684683 63684683) (.lf 68606956 69682635))) (.lf 91627618 91627618)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p9 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63552972 63552972) (.lf 68473023 69544120)) (.spT (.lf 63423570 63423570) (.lf 68372868 69410579))) (.lf 91249001 91249001)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p10 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63296448 63296448) (.lf 68239325 69244495)) (.spT (.lf 63171578 63171578) (.lf 68106305 69111474))) (.lf 90883575 90883575)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p11 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 63048933 63048933) (.lf 67940256 68968651)) (.spT (.lf 62928488 62928488) (.lf 67873973 68836084))) (.lf 90531021 90531021)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p12 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62810216 62810216) (.lf 67709496 68667035)) (.spT (.lf 62694092 62694092) (.lf 67610409 68567948))) (.lf 90191035 90191035)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p13 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62580091 62580091) (.lf 67478518 68431338)) (.spT (.lf 62468191 62468191) (.lf 67379769 68299672))) (.lf 89863329 89863329)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p14 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62358366 62358366) (.lf 67280955 68168534)) (.spT (.lf 62250596 62250596) (.lf 67149803 68037382))) (.lf 89547627 89547627)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_175_p15 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 62144857 62144857) (.lf 67018651 67896192)) (.spT (.lf 62041128 62041128) (.lf 66953267 67798116))) (.lf 89243670 89243670)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_175 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 66308318 66308318) (.lf 71301518 72691036)) (.spT (.lf 66132237 66132237) (.lf 71162529 72517299))) (.lf 95175500 95175500)) (.spT (.spC (.spT (.lf 65959074 65959074) (.lf 70954383 72299325)) (.spT (.lf 65788786 65788786) (.lf 70781492 72126434))) (.lf 94677723 94677723))) (.spC (.spT (.spC (.spT (.lf 65621332 65621332) (.lf 70607923 71932610)) (.spT (.lf 65456669 65456669) (.lf 70435877 71726154))) (.lf 94196355 94196355)) (.spT (.spC (.spT (.lf 65294756 65294756) (.lf 70264165 71538050)) (.spT (.lf 65135555 65135555) (.lf 70092956 71366841))) (.lf 93730919 93730919)))) (.spC (.spC (.spT (.spC (.spT (.lf 64979027 64979027) (.lf 69943925 71191519)) (.spT (.lf 64825135 64825135) (.lf 69807316 70986606))) (.lf 93280962 93280962)) (.spT (.spC (.spT (.lf 64673842 64673842) (.lf 69649115 70840337)) (.spT (.lf 64525113 64525113) (.lf 69479404 70670627))) (.lf 92846053 92846053))) (.spC (.spT (.spC (.spT (.lf 64378912 64378912) (.lf 69310615 70491290)) (.spT (.lf 64235206 64235206) (.lf 69175375 70356050))) (.lf 92425782 92425782)) (.spT (.spC (.spT (.lf 64093962 64093962) (.lf 69040579 70154618)) (.spT (.lf 63955147 63955147) (.lf 68872270 69986309))) (.lf 92019761 92019761))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 63818731 63818731) (.lf 68741019 69850214)) (.spT (.lf 63684683 63684683) (.lf 68606956 69682635))) (.lf 91627618 91627618)) (.spT (.spC (.spT (.lf 63552972 63552972) (.lf 68473023 69544120)) (.spT (.lf 63423570 63423570) (.lf 68372868 69410579))) (.lf 91249001 91249001))) (.spC (.spT (.spC (.spT (.lf 63296448 63296448) (.lf 68239325 69244495)) (.spT (.lf 63171578 63171578) (.lf 68106305 69111474))) (.lf 90883575 90883575)) (.spT (.spC (.spT (.lf 63048933 63048933) (.lf 67940256 68968651)) (.spT (.lf 62928488 62928488) (.lf 67873973 68836084))) (.lf 90531021 90531021)))) (.spC (.spC (.spT (.spC (.spT (.lf 62810216 62810216) (.lf 67709496 68667035)) (.spT (.lf 62694092 62694092) (.lf 67610409 68567948))) (.lf 90191035 90191035)) (.spT (.spC (.spT (.lf 62580091 62580091) (.lf 67478518 68431338)) (.spT (.lf 62468191 62468191) (.lf 67379769 68299672))) (.lf 89863329 89863329))) (.spC (.spT (.spC (.spT (.lf 62358366 62358366) (.lf 67280955 68168534)) (.spT (.lf 62250596 62250596) (.lf 67149803 68037382))) (.lf 89547627 89547627)) (.spT (.spC (.spT (.lf 62144857 62144857) (.lf 67018651 67896192)) (.spT (.lf 62041128 62041128) (.lf 66953267 67798116))) (.lf 89243670 89243670)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) c4_B0d_sub_175_p0 c4_B0d_sub_175_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) c4_B0d_sub_175_p2 c4_B0d_sub_175_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) c4_B0d_sub_175_p4 c4_B0d_sub_175_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) c4_B0d_sub_175_p6 c4_B0d_sub_175_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) c4_B0d_sub_175_p8 c4_B0d_sub_175_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) c4_B0d_sub_175_p10 c4_B0d_sub_175_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) c4_B0d_sub_175_p12 c4_B0d_sub_175_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) c4_B0d_sub_175_p14 c4_B0d_sub_175_p15))))

private theorem c4_B0d_sub_176_p0 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 118339972 118339972) (.lf 128170369 131116373)) (.spT (.lf 117721042 117721042) (.lf 127545757 130366839))) (.lf 175786391 175786391)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_176_p1 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 117122516 117122516) (.lf 127002066 129683905)) (.spT (.lf 116543799 116543799) (.lf 126384952 129005079))) (.lf 174003324 174003324)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_176_p2 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 115984328 115984328) (.lf 125813519 128395095)) (.spT (.lf 115443568 115443568) (.lf 125200393 127720656))) (.lf 172336615 172336615)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_176_p3 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114921009 114921009) (.lf 124713110 127155568)) (.spT (.lf 114416167 114416167) (.lf 124226899 126547805))) (.lf 170779875 170779875)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_176_p4 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113928582 113928582) (.lf 123688098 125989703)) (.spT (.lf 113457814 113457814) (.lf 123265954 125386641))) (.lf 169327328 169327328)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_176_p5 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113003448 113003448) (.lf 122742353 124878347)) (.spT (.lf 112565087 112565087) (.lf 122324252 124400518))) (.lf 167973749 167973749)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_176_p6 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112142353 112142353) (.lf 121873847 123879236)) (.spT (.lf 111734888 111734888) (.lf 121516446 123402701))) (.lf 166714407 166714407)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_176_p7 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111342349 111342349) (.lf 121060952 122869799)) (.spT (.lf 110964412 110964412) (.lf 120706628 122456420))) (.lf 165545021 165545021)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_176 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 118339972 118339972) (.lf 128170369 131116373)) (.spT (.lf 117721042 117721042) (.lf 127545757 130366839))) (.lf 175786391 175786391)) (.spT (.spC (.spT (.lf 117122516 117122516) (.lf 127002066 129683905)) (.spT (.lf 116543799 116543799) (.lf 126384952 129005079))) (.lf 174003324 174003324))) (.spC (.spT (.spC (.spT (.lf 115984328 115984328) (.lf 125813519 128395095)) (.spT (.lf 115443568 115443568) (.lf 125200393 127720656))) (.lf 172336615 172336615)) (.spT (.spC (.spT (.lf 114921009 114921009) (.lf 124713110 127155568)) (.spT (.lf 114416167 114416167) (.lf 124226899 126547805))) (.lf 170779875 170779875)))) (.spC (.spC (.spT (.spC (.spT (.lf 113928582 113928582) (.lf 123688098 125989703)) (.spT (.lf 113457814 113457814) (.lf 123265954 125386641))) (.lf 169327328 169327328)) (.spT (.spC (.spT (.lf 113003448 113003448) (.lf 122742353 124878347)) (.spT (.lf 112565087 112565087) (.lf 122324252 124400518))) (.lf 167973749 167973749))) (.spC (.spT (.spC (.spT (.lf 112142353 112142353) (.lf 121873847 123879236)) (.spT (.lf 111734888 111734888) (.lf 121516446 123402701))) (.lf 166714407 166714407)) (.spT (.spC (.spT (.lf 111342349 111342349) (.lf 121060952 122869799)) (.spT (.lf 110964412 110964412) (.lf 120706628 122456420))) (.lf 165545021 165545021))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B0d_sub_176_p0 c4_B0d_sub_176_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B0d_sub_176_p2 c4_B0d_sub_176_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B0d_sub_176_p4 c4_B0d_sub_176_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B0d_sub_176_p6 c4_B0d_sub_176_p7)))

private theorem c4_B0d_sub_177_p0 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 221993169 221993169) (.lf 240884651 247638236)) (.spT (.lf 219741409 219741409) (.lf 238781875 245068177))) (.lf 335769626 335769626)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_177_p1 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 217636593 217636593) (.lf 236527443 242555650)) (.spT (.lf 215670652 215670652) (.lf 234340571 240253680))) (.lf 329366394 329366394)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_177_p2 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 213836293 213836293) (.lf 232746592 238103710)) (.spT (.lf 212126915 212126915) (.lf 230933571 235837434))) (.lf 323786104 323786104)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_177_p3 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 210536545 210536545) (.lf 229280757 233940437)) (.spT (.lf 209059778 209059778) (.lf 227942542 232156151))) (.lf 318948173 318948173)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_177 :
    evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 221993169 221993169) (.lf 240884651 247638236)) (.spT (.lf 219741409 219741409) (.lf 238781875 245068177))) (.lf 335769626 335769626)) (.spT (.spC (.spT (.lf 217636593 217636593) (.lf 236527443 242555650)) (.spT (.lf 215670652 215670652) (.lf 234340571 240253680))) (.lf 329366394 329366394))) (.spC (.spT (.spC (.spT (.lf 213836293 213836293) (.lf 232746592 238103710)) (.spT (.lf 212126915 212126915) (.lf 230933571 235837434))) (.lf 323786104 323786104)) (.spT (.spC (.spT (.lf 210536545 210536545) (.lf 229280757 233940437)) (.spT (.lf 209059778 209059778) (.lf 227942542 232156151))) (.lf 318948173 318948173)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B0d_sub_177_p0 c4_B0d_sub_177_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B0d_sub_177_p2 c4_B0d_sub_177_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14650597 14650597) (.lf 15906926 16085266)) (.spT (.lf 14644181 14644181) (.lf 15906926 16085266))) (.lf 21467134 21467134)) (.spT (.spC (.spT (.lf 14637795 14637795) (.lf 15891422 16069807)) (.spT (.lf 14631439 14631439) (.lf 15891422 16069807))) (.lf 21448416 21448416))) (.spC (.spT (.lf 26922934 26922934) (.lf 29436185 29794764)) (.spT (.lf 26899458 26899458) (.lf 29421805 29766003)))) (.spT (.spC (.spT (.spC (.spT (.lf 14625114 14625114) (.lf 15878899 16056509)) (.spT (.lf 14618818 14618818) (.lf 15878899 16056509))) (.lf 21429874 21429874)) (.spT (.spC (.spT (.lf 14612552 14612552) (.lf 15863422 16041058)) (.spT (.lf 14606316 14606316) (.lf 15863422 16041058))) (.lf 21411507 21411507))) (.spC (.spT (.lf 26876204 26876204) (.lf 29378748 29744070)) (.spT (.lf 26853169 26853169) (.lf 29378748 29715352))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14600109 14600109) (.lf 15844941 16027315)) (.spT (.lf 14593932 14593932) (.lf 15844941 16027315))) (.lf 21393315 21393315)) (.spT (.spC (.spT (.lf 14587785 14587785) (.lf 15844911 16011901)) (.spT (.lf 14581667 14581667) (.lf 15829497 16011901))) (.lf 21375296 21375296))) (.spC (.spT (.lf 26830353 26830353) (.lf 29335692 29682349)) (.spT (.lf 26807755 26807755) (.lf 29335692 29668011)))) (.spT (.spC (.spT (.spC (.spT (.lf 14575578 14575578) (.lf 15829422 15996564)) (.spT (.lf 14569519 14569519) (.lf 15829422 15996564))) (.lf 21357449 21357449)) (.spT (.spC (.spT (.lf 14563489 14563489) (.lf 15813994 15981180)) (.spT (.lf 14557488 14557488) (.lf 15813994 15981180))) (.lf 21339774 21339774))) (.spC (.spT (.lf 26785372 26785372) (.lf 29307072 29639264)) (.spT (.lf 26763205 26763205) (.lf 29278452 29610644)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 43112920 43112920) (.lf 54710619 54710619)) (.spT (.lf 42998434 42998434) (.lf 54565335 54565335))) (.spC (.spT (.lf 42885845 42885845) (.lf 54422460 54422460)) (.spT (.lf 42775126 42775126) (.lf 54281956 54281956)))) (.spC (.spC (.spT (.lf 42666249 42666249) (.lf 54143791 54143791)) (.spT (.lf 42559187 42559187) (.lf 54007928 54007928))) (.spC (.spT (.lf 42453913 42453913) (.lf 53874335 53874335)) (.spT (.lf 42350403 42350403) (.lf 53742979 53742979))))) (.spC (.spC (.spC (.spT (.lf 42248630 42248630) (.lf 53613829 53613829)) (.spT (.lf 42148571 42148571) (.lf 53486853 53486853))) (.spC (.spT (.lf 42050202 42050202) (.lf 53362022 53362022)) (.spT (.lf 41953500 41953500) (.lf 53239306 53239306)))) (.spC (.spC (.spT (.lf 41858442 41858442) (.lf 53118677 53118677)) (.spT (.lf 41765006 41765006) (.lf 53000106 53000106))) (.spC (.spT (.lf 41673171 41673171) (.lf 52883566 52883566)) (.spT (.lf 41582915 41582915) (.lf 52769031 52769031)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41494219 41494219) (.lf 52656475 52656475)) (.spT (.lf 41407062 41407062) (.lf 52545872 52545872))) (.spC (.spT (.lf 41321425 41321425) (.lf 52437199 52437199)) (.spT (.lf 41237289 41237289) (.lf 52330429 52330429)))) (.spC (.spC (.spT (.lf 41154636 41154636) (.lf 52225542 52225542)) (.spT (.lf 41073447 41073447) (.lf 52122512 52122512))) (.spC (.spT (.lf 40993705 40993705) (.lf 52021319 52021319)) (.spT (.lf 40915393 40915393) (.lf 51921940 51921940))))) (.spC (.spC (.spC (.spT (.lf 40838493 40838493) (.lf 51824355 51824355)) (.spT (.lf 40762991 40762991) (.lf 51728541 51728541))) (.spC (.spT (.lf 40688869 40688869) (.lf 51634480 51634480)) (.spT (.lf 40616112 40616112) (.lf 51542152 51542152)))) (.spC (.spC (.spT (.lf 40544706 40544706) (.lf 51451536 51451536)) (.spT (.lf 40474635 40474635) (.lf 51362615 51362615))) (.spC (.spT (.lf 40405884 40405884) (.lf 51275371 51275371)) (.spT (.lf 40338441 40338441) (.lf 51189784 51189784))))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 66308318 66308318) (.lf 71301518 72691036)) (.spT (.lf 66132237 66132237) (.lf 71162529 72517299))) (.lf 95175500 95175500)) (.spT (.spC (.spT (.lf 65959074 65959074) (.lf 70954383 72299325)) (.spT (.lf 65788786 65788786) (.lf 70781492 72126434))) (.lf 94677723 94677723))) (.spC (.spT (.spC (.spT (.lf 65621332 65621332) (.lf 70607923 71932610)) (.spT (.lf 65456669 65456669) (.lf 70435877 71726154))) (.lf 94196355 94196355)) (.spT (.spC (.spT (.lf 65294756 65294756) (.lf 70264165 71538050)) (.spT (.lf 65135555 65135555) (.lf 70092956 71366841))) (.lf 93730919 93730919)))) (.spC (.spC (.spT (.spC (.spT (.lf 64979027 64979027) (.lf 69943925 71191519)) (.spT (.lf 64825135 64825135) (.lf 69807316 70986606))) (.lf 93280962 93280962)) (.spT (.spC (.spT (.lf 64673842 64673842) (.lf 69649115 70840337)) (.spT (.lf 64525113 64525113) (.lf 69479404 70670627))) (.lf 92846053 92846053))) (.spC (.spT (.spC (.spT (.lf 64378912 64378912) (.lf 69310615 70491290)) (.spT (.lf 64235206 64235206) (.lf 69175375 70356050))) (.lf 92425782 92425782)) (.spT (.spC (.spT (.lf 64093962 64093962) (.lf 69040579 70154618)) (.spT (.lf 63955147 63955147) (.lf 68872270 69986309))) (.lf 92019761 92019761))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 63818731 63818731) (.lf 68741019 69850214)) (.spT (.lf 63684683 63684683) (.lf 68606956 69682635))) (.lf 91627618 91627618)) (.spT (.spC (.spT (.lf 63552972 63552972) (.lf 68473023 69544120)) (.spT (.lf 63423570 63423570) (.lf 68372868 69410579))) (.lf 91249001 91249001))) (.spC (.spT (.spC (.spT (.lf 63296448 63296448) (.lf 68239325 69244495)) (.spT (.lf 63171578 63171578) (.lf 68106305 69111474))) (.lf 90883575 90883575)) (.spT (.spC (.spT (.lf 63048933 63048933) (.lf 67940256 68968651)) (.spT (.lf 62928488 62928488) (.lf 67873973 68836084))) (.lf 90531021 90531021)))) (.spC (.spC (.spT (.spC (.spT (.lf 62810216 62810216) (.lf 67709496 68667035)) (.spT (.lf 62694092 62694092) (.lf 67610409 68567948))) (.lf 90191035 90191035)) (.spT (.spC (.spT (.lf 62580091 62580091) (.lf 67478518 68431338)) (.spT (.lf 62468191 62468191) (.lf 67379769 68299672))) (.lf 89863329 89863329))) (.spC (.spT (.spC (.spT (.lf 62358366 62358366) (.lf 67280955 68168534)) (.spT (.lf 62250596 62250596) (.lf 67149803 68037382))) (.lf 89547627 89547627)) (.spT (.spC (.spT (.lf 62144857 62144857) (.lf 67018651 67896192)) (.spT (.lf 62041128 62041128) (.lf 66953267 67798116))) (.lf 89243670 89243670)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 118339972 118339972) (.lf 128170369 131116373)) (.spT (.lf 117721042 117721042) (.lf 127545757 130366839))) (.lf 175786391 175786391)) (.spT (.spC (.spT (.lf 117122516 117122516) (.lf 127002066 129683905)) (.spT (.lf 116543799 116543799) (.lf 126384952 129005079))) (.lf 174003324 174003324))) (.spC (.spT (.spC (.spT (.lf 115984328 115984328) (.lf 125813519 128395095)) (.spT (.lf 115443568 115443568) (.lf 125200393 127720656))) (.lf 172336615 172336615)) (.spT (.spC (.spT (.lf 114921009 114921009) (.lf 124713110 127155568)) (.spT (.lf 114416167 114416167) (.lf 124226899 126547805))) (.lf 170779875 170779875)))) (.spC (.spC (.spT (.spC (.spT (.lf 113928582 113928582) (.lf 123688098 125989703)) (.spT (.lf 113457814 113457814) (.lf 123265954 125386641))) (.lf 169327328 169327328)) (.spT (.spC (.spT (.lf 113003448 113003448) (.lf 122742353 124878347)) (.spT (.lf 112565087 112565087) (.lf 122324252 124400518))) (.lf 167973749 167973749))) (.spC (.spT (.spC (.spT (.lf 112142353 112142353) (.lf 121873847 123879236)) (.spT (.lf 111734888 111734888) (.lf 121516446 123402701))) (.lf 166714407 166714407)) (.spT (.spC (.spT (.lf 111342349 111342349) (.lf 121060952 122869799)) (.spT (.lf 110964412 110964412) (.lf 120706628 122456420))) (.lf 165545021 165545021))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 221993169 221993169) (.lf 240884651 247638236)) (.spT (.lf 219741409 219741409) (.lf 238781875 245068177))) (.lf 335769626 335769626)) (.spT (.spC (.spT (.lf 217636593 217636593) (.lf 236527443 242555650)) (.spT (.lf 215670652 215670652) (.lf 234340571 240253680))) (.lf 329366394 329366394))) (.spC (.spT (.spC (.spT (.lf 213836293 213836293) (.lf 232746592 238103710)) (.spT (.lf 212126915 212126915) (.lf 230933571 235837434))) (.lf 323786104 323786104)) (.spT (.spC (.spT (.lf 210536545 210536545) (.lf 229280757 233940437)) (.spT (.lf 209059778 209059778) (.lf 227942542 232156151))) (.lf 318948173 318948173)))) = true) :=
  ⟨c4_B0d_sub_173, c4_B0d_sub_174, c4_B0d_sub_175, c4_B0d_sub_176, c4_B0d_sub_177⟩
