-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:49:42.109403+00:00
-- url     : https://prove2.me/submissions/eed3afc4-9b58-4ebb-b6cf-a0b90343ce6e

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

private theorem c4_B4_sub_43_p0 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10868636 10868636) (.lf 10986288 13487027)) (.spT (.lf 10853930 10853930) (.lf 10975580 13476319))) (.lf 13692719 16813940)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_43_p1 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10839284 10839284) (.lf 10943519 13434779)) (.spT (.lf 10824699 10824699) (.lf 10954206 13456153))) (.lf 13666053 16787274)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_43_p2 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24470450 30181573) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_43_p3 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10810173 10810173) (.lf 10937889 13438424)) (.spT (.lf 10795706 10795706) (.lf 10900722 13390637))) (.lf 13646022 16770284)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_43_p4 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10781297 10781297) (.lf 10911294 13407439)) (.spT (.lf 10766948 10766948) (.lf 10879483 13365024))) (.lf 13626071 16750334)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_43_p5 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24410766 30118613) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_43_p6 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10752656 10752656) (.lf 10888670 13387224)) (.spT (.lf 10738422 10738422) (.lf 10878099 13376653))) (.lf 13584616 16698806)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_43_p7 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10724246 10724246) (.lf 10841121 13324739)) (.spT (.lf 10710126 10710126) (.lf 10830565 13314183))) (.lf 13564804 16678994)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_43_p8 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24375048 30090234) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_43_p9 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10696064 10696064) (.lf 10819929 13301975)) (.spT (.lf 10682057 10682057) (.lf 10809384 13291429))) (.lf 13551483 16668754)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_43_p10 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10668107 10668107) (.lf 10798889 13282170)) (.spT (.lf 10654212 10654212) (.lf 10788364 13271645))) (.lf 13525131 16642402)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_43_p11 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 24416082 30056334) (.lf 24392191 30032443)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_43 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10868636 10868636) (.lf 10986288 13487027)) (.spT (.lf 10853930 10853930) (.lf 10975580 13476319))) (.lf 13692719 16813940)) (.spT (.spC (.spT (.lf 10839284 10839284) (.lf 10943519 13434779)) (.spT (.lf 10824699 10824699) (.lf 10954206 13456153))) (.lf 13666053 16787274))) (.lf 24470450 30181573)) (.spT (.spC (.spT (.spC (.spT (.lf 10810173 10810173) (.lf 10937889 13438424)) (.spT (.lf 10795706 10795706) (.lf 10900722 13390637))) (.lf 13646022 16770284)) (.spT (.spC (.spT (.lf 10781297 10781297) (.lf 10911294 13407439)) (.spT (.lf 10766948 10766948) (.lf 10879483 13365024))) (.lf 13626071 16750334))) (.lf 24410766 30118613))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10752656 10752656) (.lf 10888670 13387224)) (.spT (.lf 10738422 10738422) (.lf 10878099 13376653))) (.lf 13584616 16698806)) (.spT (.spC (.spT (.lf 10724246 10724246) (.lf 10841121 13324739)) (.spT (.lf 10710126 10710126) (.lf 10830565 13314183))) (.lf 13564804 16678994))) (.lf 24375048 30090234)) (.spT (.spC (.spT (.spC (.spT (.lf 10696064 10696064) (.lf 10819929 13301975)) (.spT (.lf 10682057 10682057) (.lf 10809384 13291429))) (.lf 13551483 16668754)) (.spT (.spC (.spT (.lf 10668107 10668107) (.lf 10798889 13282170)) (.spT (.lf 10654212 10654212) (.lf 10788364 13271645))) (.lf 13525131 16642402))) (.spC (.lf 24416082 30056334) (.lf 24392191 30032443))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩) (by decide +kernel) c4_B4_sub_43_p0 c4_B4_sub_43_p1) c4_B4_sub_43_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩) (by decide +kernel) c4_B4_sub_43_p3 c4_B4_sub_43_p4) c4_B4_sub_43_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩) (by decide +kernel) c4_B4_sub_43_p6 c4_B4_sub_43_p7) c4_B4_sub_43_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩) (by decide +kernel) c4_B4_sub_43_p9 c4_B4_sub_43_p10) c4_B4_sub_43_p11)))

private theorem c4_B4_sub_44_p0 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10640373 10640373) (.lf 10788286 13275573)) (.spT (.lf 10626589 10626589) (.lf 10772522 13259809))) (.lf 13505270 16625616)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_44_p1 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10612860 10612860) (.lf 10756795 13239759)) (.spT (.lf 10599185 10599185) (.lf 10746301 13229265))) (.lf 13485554 16605901)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_44_p2 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 24392248 30041335) (.lf 24356500 29993670)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_44_p3 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10585564 10585564) (.lf 10735806 13217566)) (.spT (.lf 10571997 10571997) (.lf 10725332 13207092))) (.lf 13459241 16577139)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_44_p4 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10558484 10558484) (.lf 10688699 13157745)) (.spT (.lf 10545023 10545023) (.lf 10673065 13136900))) (.lf 13393650 16485312)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_44_p5 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24465359 24465359) (.lf 24368439 30026938)) (.spT (.lf 24450190 24450190) (.lf 24344654 30003152))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_44_p6 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10531616 10531616) (.lf 10684870 13160961)) (.spT (.lf 10518261 10518261) (.lf 10674446 13150536))) (.lf 13395383 16499382)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_44_p7 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10504958 10504958) (.lf 10664223 13141527)) (.spT (.lf 10491708 10491708) (.lf 10653819 13131123))) (.lf 13369499 16473497)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_44_p8 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24435216 24435216) (.lf 24309062 29964439)) (.spT (.lf 24420435 24420435) (.lf 24297198 29952575))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_44_p9 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10478509 10478509) (.lf 10643224 13118750)) (.spT (.lf 10465361 10465361) (.lf 10596429 13056357))) (.lf 13362728 16469831)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_44_p10 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10452265 10452265) (.lf 10607089 13073457)) (.spT (.lf 10439219 10439219) (.lf 10586332 13047510))) (.lf 13336906 16444009)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_44_p11 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24405844 24405844) (.lf 24308975 29984907)) (.spT (.lf 24391441 24391441) (.lf 24285305 29961237))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_44 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10640373 10640373) (.lf 10788286 13275573)) (.spT (.lf 10626589 10626589) (.lf 10772522 13259809))) (.lf 13505270 16625616)) (.spT (.spC (.spT (.lf 10612860 10612860) (.lf 10756795 13239759)) (.spT (.lf 10599185 10599185) (.lf 10746301 13229265))) (.lf 13485554 16605901))) (.spC (.lf 24392248 30041335) (.lf 24356500 29993670))) (.spT (.spC (.spT (.spC (.spT (.lf 10585564 10585564) (.lf 10735806 13217566)) (.spT (.lf 10571997 10571997) (.lf 10725332 13207092))) (.lf 13459241 16577139)) (.spT (.spC (.spT (.lf 10558484 10558484) (.lf 10688699 13157745)) (.spT (.lf 10545023 10545023) (.lf 10673065 13136900))) (.lf 13393650 16485312))) (.spC (.spT (.lf 24465359 24465359) (.lf 24368439 30026938)) (.spT (.lf 24450190 24450190) (.lf 24344654 30003152))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10531616 10531616) (.lf 10684870 13160961)) (.spT (.lf 10518261 10518261) (.lf 10674446 13150536))) (.lf 13395383 16499382)) (.spT (.spC (.spT (.lf 10504958 10504958) (.lf 10664223 13141527)) (.spT (.lf 10491708 10491708) (.lf 10653819 13131123))) (.lf 13369499 16473497))) (.spC (.spT (.lf 24435216 24435216) (.lf 24309062 29964439)) (.spT (.lf 24420435 24420435) (.lf 24297198 29952575)))) (.spT (.spC (.spT (.spC (.spT (.lf 10478509 10478509) (.lf 10643224 13118750)) (.spT (.lf 10465361 10465361) (.lf 10596429 13056357))) (.lf 13362728 16469831)) (.spT (.spC (.spT (.lf 10452265 10452265) (.lf 10607089 13073457)) (.spT (.lf 10439219 10439219) (.lf 10586332 13047510))) (.lf 13336906 16444009))) (.spC (.spT (.lf 24405844 24405844) (.lf 24308975 29984907)) (.spT (.lf 24391441 24391441) (.lf 24285305 29961237)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩) (by decide +kernel) c4_B4_sub_44_p0 c4_B4_sub_44_p1) c4_B4_sub_44_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩) (by decide +kernel) c4_B4_sub_44_p3 c4_B4_sub_44_p4) c4_B4_sub_44_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩) (by decide +kernel) c4_B4_sub_44_p6 c4_B4_sub_44_p7) c4_B4_sub_44_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩) (by decide +kernel) c4_B4_sub_44_p9 c4_B4_sub_44_p10) c4_B4_sub_44_p11)))

private theorem c4_B4_sub_45_p0 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 41850510 53511344) (.lf 41850510 53511344)) (.spC (.lf 41687351 53205419) (.lf 41687351 53205419))) (.spC (.spC (.lf 41565259 52940999) (.lf 41565259 52940999)) (.spC (.lf 41443723 52697927) (.lf 41443723 52697927)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_45_p1 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 41322656 52455083) (.lf 41282302 52394552)) (.spC (.lf 41201830 52213430) (.spT (.lf 41594243 41594243) (.lf 41201830 52193312)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_45_p2 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41511191 41511191) (.lf 41141515 52092800)) (.spT (.lf 41431419 41431419) (.lf 41121436 51992406))) (.spC (.spT (.lf 41354800 41354800) (.lf 41061238 51892129)) (.spT (.lf 41281210 41281210) (.lf 41021159 51811970)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_45_p3 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41210535 41210535) (.lf 41002935 51735362)) (.spT (.lf 41142664 41142664) (.lf 40962913 51655317))) (.spC (.spT (.lf 41077493 41077493) (.lf 40922949 51575370)) (.spT (.lf 41014922 41014922) (.lf 40902967 51495443)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_45_p4 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40954857 40954857) (.lf 40863072 51415680)) (.spT (.lf 40897208 40897208) (.lf 40843119 51355822))) (.spC (.spT (.lf 40841887 40841887) (.lf 40823186 51295994)) (.spT (.lf 40788814 40788814) (.lf 40803253 51216261)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_45_p5 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40737910 40737910) (.lf 40783494 51157005)) (.spT (.lf 40689099 40689099) (.lf 40763580 51097263))) (.spC (.spT (.lf 40642312 40642312) (.lf 40743686 51037561)) (.spT (.lf 40597479 40597479) (.lf 40743686 50997772)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_45_p6 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40554534 40554534) (.lf 40723782 50938147)) (.spT (.lf 40513417 40513417) (.lf 40703897 50898378))) (.spC (.spT (.lf 40474067 40474067) (.lf 40703917 50838801)) (.spT (.lf 40436426 40436426) (.lf 40684051 50799071)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_45 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 41850510 53511344) (.lf 41850510 53511344)) (.spC (.lf 41687351 53205419) (.lf 41687351 53205419))) (.spC (.spC (.lf 41565259 52940999) (.lf 41565259 52940999)) (.spC (.lf 41443723 52697927) (.lf 41443723 52697927)))) (.spC (.spC (.spC (.lf 41322656 52455083) (.lf 41282302 52394552)) (.spC (.lf 41201830 52213430) (.spT (.lf 41594243 41594243) (.lf 41201830 52193312)))) (.spC (.spC (.spT (.lf 41511191 41511191) (.lf 41141515 52092800)) (.spT (.lf 41431419 41431419) (.lf 41121436 51992406))) (.spC (.spT (.lf 41354800 41354800) (.lf 41061238 51892129)) (.spT (.lf 41281210 41281210) (.lf 41021159 51811970)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41210535 41210535) (.lf 41002935 51735362)) (.spT (.lf 41142664 41142664) (.lf 40962913 51655317))) (.spC (.spT (.lf 41077493 41077493) (.lf 40922949 51575370)) (.spT (.lf 41014922 41014922) (.lf 40902967 51495443)))) (.spC (.spC (.spT (.lf 40954857 40954857) (.lf 40863072 51415680)) (.spT (.lf 40897208 40897208) (.lf 40843119 51355822))) (.spC (.spT (.lf 40841887 40841887) (.lf 40823186 51295994)) (.spT (.lf 40788814 40788814) (.lf 40803253 51216261))))) (.spC (.spC (.spC (.spT (.lf 40737910 40737910) (.lf 40783494 51157005)) (.spT (.lf 40689099 40689099) (.lf 40763580 51097263))) (.spC (.spT (.lf 40642312 40642312) (.lf 40743686 51037561)) (.spT (.lf 40597479 40597479) (.lf 40743686 50997772)))) (.spC (.spC (.spT (.lf 40554534 40554534) (.lf 40723782 50938147)) (.spT (.lf 40513417 40513417) (.lf 40703897 50898378))) (.spC (.spT (.lf 40474067 40474067) (.lf 40703917 50838801)) (.spT (.lf 40436426 40436426) (.lf 40684051 50799071))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B4_sub_45_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B4_sub_45_p1 c4_B4_sub_45_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B4_sub_45_p3 c4_B4_sub_45_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B4_sub_45_p5 c4_B4_sub_45_p6)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10868636 10868636) (.lf 10986288 13487027)) (.spT (.lf 10853930 10853930) (.lf 10975580 13476319))) (.lf 13692719 16813940)) (.spT (.spC (.spT (.lf 10839284 10839284) (.lf 10943519 13434779)) (.spT (.lf 10824699 10824699) (.lf 10954206 13456153))) (.lf 13666053 16787274))) (.lf 24470450 30181573)) (.spT (.spC (.spT (.spC (.spT (.lf 10810173 10810173) (.lf 10937889 13438424)) (.spT (.lf 10795706 10795706) (.lf 10900722 13390637))) (.lf 13646022 16770284)) (.spT (.spC (.spT (.lf 10781297 10781297) (.lf 10911294 13407439)) (.spT (.lf 10766948 10766948) (.lf 10879483 13365024))) (.lf 13626071 16750334))) (.lf 24410766 30118613))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10752656 10752656) (.lf 10888670 13387224)) (.spT (.lf 10738422 10738422) (.lf 10878099 13376653))) (.lf 13584616 16698806)) (.spT (.spC (.spT (.lf 10724246 10724246) (.lf 10841121 13324739)) (.spT (.lf 10710126 10710126) (.lf 10830565 13314183))) (.lf 13564804 16678994))) (.lf 24375048 30090234)) (.spT (.spC (.spT (.spC (.spT (.lf 10696064 10696064) (.lf 10819929 13301975)) (.spT (.lf 10682057 10682057) (.lf 10809384 13291429))) (.lf 13551483 16668754)) (.spT (.spC (.spT (.lf 10668107 10668107) (.lf 10798889 13282170)) (.spT (.lf 10654212 10654212) (.lf 10788364 13271645))) (.lf 13525131 16642402))) (.spC (.lf 24416082 30056334) (.lf 24392191 30032443))))) = true) ∧
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10640373 10640373) (.lf 10788286 13275573)) (.spT (.lf 10626589 10626589) (.lf 10772522 13259809))) (.lf 13505270 16625616)) (.spT (.spC (.spT (.lf 10612860 10612860) (.lf 10756795 13239759)) (.spT (.lf 10599185 10599185) (.lf 10746301 13229265))) (.lf 13485554 16605901))) (.spC (.lf 24392248 30041335) (.lf 24356500 29993670))) (.spT (.spC (.spT (.spC (.spT (.lf 10585564 10585564) (.lf 10735806 13217566)) (.spT (.lf 10571997 10571997) (.lf 10725332 13207092))) (.lf 13459241 16577139)) (.spT (.spC (.spT (.lf 10558484 10558484) (.lf 10688699 13157745)) (.spT (.lf 10545023 10545023) (.lf 10673065 13136900))) (.lf 13393650 16485312))) (.spC (.spT (.lf 24465359 24465359) (.lf 24368439 30026938)) (.spT (.lf 24450190 24450190) (.lf 24344654 30003152))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10531616 10531616) (.lf 10684870 13160961)) (.spT (.lf 10518261 10518261) (.lf 10674446 13150536))) (.lf 13395383 16499382)) (.spT (.spC (.spT (.lf 10504958 10504958) (.lf 10664223 13141527)) (.spT (.lf 10491708 10491708) (.lf 10653819 13131123))) (.lf 13369499 16473497))) (.spC (.spT (.lf 24435216 24435216) (.lf 24309062 29964439)) (.spT (.lf 24420435 24420435) (.lf 24297198 29952575)))) (.spT (.spC (.spT (.spC (.spT (.lf 10478509 10478509) (.lf 10643224 13118750)) (.spT (.lf 10465361 10465361) (.lf 10596429 13056357))) (.lf 13362728 16469831)) (.spT (.spC (.spT (.lf 10452265 10452265) (.lf 10607089 13073457)) (.spT (.lf 10439219 10439219) (.lf 10586332 13047510))) (.lf 13336906 16444009))) (.spC (.spT (.lf 24405844 24405844) (.lf 24308975 29984907)) (.spT (.lf 24391441 24391441) (.lf 24285305 29961237)))))) = true) ∧
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 41850510 53511344) (.lf 41850510 53511344)) (.spC (.lf 41687351 53205419) (.lf 41687351 53205419))) (.spC (.spC (.lf 41565259 52940999) (.lf 41565259 52940999)) (.spC (.lf 41443723 52697927) (.lf 41443723 52697927)))) (.spC (.spC (.spC (.lf 41322656 52455083) (.lf 41282302 52394552)) (.spC (.lf 41201830 52213430) (.spT (.lf 41594243 41594243) (.lf 41201830 52193312)))) (.spC (.spC (.spT (.lf 41511191 41511191) (.lf 41141515 52092800)) (.spT (.lf 41431419 41431419) (.lf 41121436 51992406))) (.spC (.spT (.lf 41354800 41354800) (.lf 41061238 51892129)) (.spT (.lf 41281210 41281210) (.lf 41021159 51811970)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41210535 41210535) (.lf 41002935 51735362)) (.spT (.lf 41142664 41142664) (.lf 40962913 51655317))) (.spC (.spT (.lf 41077493 41077493) (.lf 40922949 51575370)) (.spT (.lf 41014922 41014922) (.lf 40902967 51495443)))) (.spC (.spC (.spT (.lf 40954857 40954857) (.lf 40863072 51415680)) (.spT (.lf 40897208 40897208) (.lf 40843119 51355822))) (.spC (.spT (.lf 40841887 40841887) (.lf 40823186 51295994)) (.spT (.lf 40788814 40788814) (.lf 40803253 51216261))))) (.spC (.spC (.spC (.spT (.lf 40737910 40737910) (.lf 40783494 51157005)) (.spT (.lf 40689099 40689099) (.lf 40763580 51097263))) (.spC (.spT (.lf 40642312 40642312) (.lf 40743686 51037561)) (.spT (.lf 40597479 40597479) (.lf 40743686 50997772)))) (.spC (.spC (.spT (.lf 40554534 40554534) (.lf 40723782 50938147)) (.spT (.lf 40513417 40513417) (.lf 40703897 50898378))) (.spC (.spT (.lf 40474067 40474067) (.lf 40703917 50838801)) (.spT (.lf 40436426 40436426) (.lf 40684051 50799071))))))) = true) :=
  ⟨c4_B4_sub_43, c4_B4_sub_44, c4_B4_sub_45⟩
