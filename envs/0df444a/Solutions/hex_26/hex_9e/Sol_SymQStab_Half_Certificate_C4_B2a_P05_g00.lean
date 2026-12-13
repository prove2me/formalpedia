-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P05_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:08:44.58501+00:00
-- url     : https://prove2.me/submissions/5c7313e5-d519-408e-822c-734d2c7097e8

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_94_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14244814 15604950) (.lf 20207648 20207648)) (.spT (.lf 14230917 15574924) (.lf 20183406 20183406))) (.spC (.spT (.lf 25360653 25360653) (.lf 26502131 28993474)) (.spT (.lf 25337343 25337343) (.lf 26476250 28954652)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_94_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14217033 15551615) (.lf 20159348 20159348)) (.spT (.lf 14203163 15537935) (.lf 20135471 20135471))) (.spC (.spT (.lf 25314234 25314234) (.lf 26463360 28930316)) (.spT (.lf 25291324 25291324) (.lf 26437530 28904485)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_94_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14175422 15511809) (.lf 20111774 20111774)) (.spT (.lf 14154647 15483188) (.lf 20088256 20088256))) (.spC (.spT (.lf 25268612 25268612) (.lf 26424577 28882685)) (.spT (.lf 25246095 25246095) (.lf 26411681 28856893)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_94_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14140851 15459968) (.lf 20064914 20064914)) (.spT (.lf 14127028 15446335) (.lf 20041749 20041749))) (.spC (.spT (.lf 25223772 25223772) (.lf 26385888 28832558)) (.spT (.lf 25201642 25201642) (.lf 26373017 28806815)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_94_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14106361 15418739) (.lf 20018757 20018757)) (.spT (.lf 14085667 15390230) (.lf 19995937 19995937))) (.spC (.spT (.lf 25179702 25179702) (.lf 26347248 28780140)) (.spT (.lf 25157951 25157951) (.lf 26334402 28754448)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_94_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14069379 15367642) (.lf 19973288 19973288)) (.spT (.lf 14055679 15289656) (.lf 19950809 19950809))) (.spC (.spT (.lf 25136388 25136388) (.lf 26315275 28730224)) (.spT (.lf 25115011 25115011) (.lf 26302413 28704500)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_94_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14035130 15265354) (.lf 19928499 19928499)) (.spT (.lf 14021450 15251926) (.lf 19906354 19906354))) (.spC (.spT (.lf 25093818 25093818) (.lf 26276802 28683051)) (.spT (.lf 25072808 25072808) (.lf 26263959 28657365)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_94_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14000905 15222202) (.lf 19884376 19884376)) (.spT (.spC (.lf 13987252 15200784) (.lf 13987252 15200784)) (.lf 19862561 19862561))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_94_p8 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25051980 25051980) (.lf 26251141 28633225)) (.spT (.lf 25031331 25031331) (.lf 26225505 28607589))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_94 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14244814 15604950) (.lf 20207648 20207648)) (.spT (.lf 14230917 15574924) (.lf 20183406 20183406))) (.spC (.spT (.lf 25360653 25360653) (.lf 26502131 28993474)) (.spT (.lf 25337343 25337343) (.lf 26476250 28954652)))) (.spT (.spC (.spT (.lf 14217033 15551615) (.lf 20159348 20159348)) (.spT (.lf 14203163 15537935) (.lf 20135471 20135471))) (.spC (.spT (.lf 25314234 25314234) (.lf 26463360 28930316)) (.spT (.lf 25291324 25291324) (.lf 26437530 28904485))))) (.spC (.spT (.spC (.spT (.lf 14175422 15511809) (.lf 20111774 20111774)) (.spT (.lf 14154647 15483188) (.lf 20088256 20088256))) (.spC (.spT (.lf 25268612 25268612) (.lf 26424577 28882685)) (.spT (.lf 25246095 25246095) (.lf 26411681 28856893)))) (.spT (.spC (.spT (.lf 14140851 15459968) (.lf 20064914 20064914)) (.spT (.lf 14127028 15446335) (.lf 20041749 20041749))) (.spC (.spT (.lf 25223772 25223772) (.lf 26385888 28832558)) (.spT (.lf 25201642 25201642) (.lf 26373017 28806815)))))) (.spC (.spC (.spT (.spC (.spT (.lf 14106361 15418739) (.lf 20018757 20018757)) (.spT (.lf 14085667 15390230) (.lf 19995937 19995937))) (.spC (.spT (.lf 25179702 25179702) (.lf 26347248 28780140)) (.spT (.lf 25157951 25157951) (.lf 26334402 28754448)))) (.spT (.spC (.spT (.lf 14069379 15367642) (.lf 19973288 19973288)) (.spT (.lf 14055679 15289656) (.lf 19950809 19950809))) (.spC (.spT (.lf 25136388 25136388) (.lf 26315275 28730224)) (.spT (.lf 25115011 25115011) (.lf 26302413 28704500))))) (.spC (.spT (.spC (.spT (.lf 14035130 15265354) (.lf 19928499 19928499)) (.spT (.lf 14021450 15251926) (.lf 19906354 19906354))) (.spC (.spT (.lf 25093818 25093818) (.lf 26276802 28683051)) (.spT (.lf 25072808 25072808) (.lf 26263959 28657365)))) (.spT (.spC (.spT (.lf 14000905 15222202) (.lf 19884376 19884376)) (.spT (.spC (.lf 13987252 15200784) (.lf 13987252 15200784)) (.lf 19862561 19862561))) (.spC (.spT (.lf 25051980 25051980) (.lf 26251141 28633225)) (.spT (.lf 25031331 25031331) (.lf 26225505 28607589))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) c4_B2a_sub_94_p0 c4_B2a_sub_94_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) c4_B2a_sub_94_p2 c4_B2a_sub_94_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) c4_B2a_sub_94_p4 c4_B2a_sub_94_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) c4_B2a_sub_94_p6 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_94_p7 c4_B2a_sub_94_p8))))

private theorem c4_B2a_sub_95_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 13966970 15179198) (.lf 13939691 15186018)) (.lf 19840908 19840908)) (.spT (.spC (.lf 13946520 15159124) (.spT (.lf 13349754 13349754) (.lf 13919281 15159124))) (.lf 19819417 19819417))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_95_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25010861 25010861) (.lf 26213076 28596956)) (.spT (.lf 24990568 24990568) (.lf 26187478 28571358))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_95_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13338330 13338330) (.lf 13912505 15150282)) (.spT (.lf 13326941 13326941) (.lf 13905701 15136675))) (.lf 19798086 19798086)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_95_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13315587 13315587) (.lf 13892122 15127737)) (.spT (.lf 13304267 13304267) (.lf 13878529 15114144))) (.lf 19776913 19776913)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_95_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24970450 24970450) (.lf 26174703 28544897)) (.spT (.lf 24950506 24950506) (.lf 26161929 28519348))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_95_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13292982 13292982) (.lf 13871752 15098715)) (.spT (.lf 13281731 13281731) (.lf 13858179 15085142))) (.lf 19755898 19755898)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_95_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13270514 13270514) (.lf 13844632 15069423)) (.spT (.lf 13259332 13259332) (.lf 13844632 15062643))) (.lf 19735039 19735039)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_95_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24930735 24930735) (.lf 26149080 28500219)) (.spT (.lf 24911135 24911135) (.lf 26136324 28474708))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_95_p8 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13248183 13248183) (.lf 13831138 15053857)) (.spT (.lf 13237068 13237068) (.lf 13817592 15040310))) (.lf 19714334 19714334)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_95_p9 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13225986 13225986) (.lf 13817618 15027013)) (.spT (.lf 13214938 13214938) (.lf 13804085 15013479))) (.lf 19693783 19693783)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_95_p10 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24891705 24891705) (.lf 26117052 28454673)) (.spT (.lf 24872443 24872443) (.lf 26104281 28429131))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_95 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 13966970 15179198) (.lf 13939691 15186018)) (.lf 19840908 19840908)) (.spT (.spC (.lf 13946520 15159124) (.spT (.lf 13349754 13349754) (.lf 13919281 15159124))) (.lf 19819417 19819417))) (.spC (.spT (.lf 25010861 25010861) (.lf 26213076 28596956)) (.spT (.lf 24990568 24990568) (.lf 26187478 28571358)))) (.spT (.spC (.spT (.spC (.spT (.lf 13338330 13338330) (.lf 13912505 15150282)) (.spT (.lf 13326941 13326941) (.lf 13905701 15136675))) (.lf 19798086 19798086)) (.spT (.spC (.spT (.lf 13315587 13315587) (.lf 13892122 15127737)) (.spT (.lf 13304267 13304267) (.lf 13878529 15114144))) (.lf 19776913 19776913))) (.spC (.spT (.lf 24970450 24970450) (.lf 26174703 28544897)) (.spT (.lf 24950506 24950506) (.lf 26161929 28519348))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13292982 13292982) (.lf 13871752 15098715)) (.spT (.lf 13281731 13281731) (.lf 13858179 15085142))) (.lf 19755898 19755898)) (.spT (.spC (.spT (.lf 13270514 13270514) (.lf 13844632 15069423)) (.spT (.lf 13259332 13259332) (.lf 13844632 15062643))) (.lf 19735039 19735039))) (.spC (.spT (.lf 24930735 24930735) (.lf 26149080 28500219)) (.spT (.lf 24911135 24911135) (.lf 26136324 28474708)))) (.spT (.spC (.spT (.spC (.spT (.lf 13248183 13248183) (.lf 13831138 15053857)) (.spT (.lf 13237068 13237068) (.lf 13817592 15040310))) (.lf 19714334 19714334)) (.spT (.spC (.spT (.lf 13225986 13225986) (.lf 13817618 15027013)) (.spT (.lf 13214938 13214938) (.lf 13804085 15013479))) (.lf 19693783 19693783))) (.spC (.spT (.lf 24891705 24891705) (.lf 26117052 28454673)) (.spT (.lf 24872443 24872443) (.lf 26104281 28429131)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_95_p0 c4_B2a_sub_95_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩) (by decide +kernel) c4_B2a_sub_95_p2 c4_B2a_sub_95_p3) c4_B2a_sub_95_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩) (by decide +kernel) c4_B2a_sub_95_p5 c4_B2a_sub_95_p6) c4_B2a_sub_95_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩) (by decide +kernel) c4_B2a_sub_95_p8 c4_B2a_sub_95_p9) c4_B2a_sub_95_p10)))

private theorem c4_B2a_sub_96_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13203924 13203924) (.lf 13794594 14997929)) (.spT (.lf 13192942 13192942) (.lf 13781084 14991174))) (.lf 19673384 19673384)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_96_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13181994 13181994) (.lf 13767665 14976808)) (.spT (.lf 13171078 13171078) (.lf 13760916 14970059))) (.lf 19653136 19653136)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_96_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24853348 24853348) (.lf 26091727 28418287)) (.spT (.lf 24834420 24834420) (.lf 26066222 28392782))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_96_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13160195 13160195) (.lf 13754217 14961808)) (.spT (.lf 13149345 13149345) (.lf 13740732 14948323))) (.lf 19633038 19633038)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_96_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13138528 13138528) (.lf 13734118 14935288)) (.spT (.lf 13127742 13127742) (.lf 13720653 14915091))) (.lf 19613088 19613088)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_96_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24815655 24815655) (.lf 26053544 28369122)) (.spT (.lf 24797054 24797054) (.lf 26040810 28343654))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_96_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13116989 13116989) (.lf 13713954 14905668)) (.spT (.lf 13106269 13106269) (.lf 13720679 14905668))) (.lf 19593286 19593286)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_96_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13095580 13095580) (.lf 13693861 14884622)) (.spT (.lf 13084923 13084923) (.lf 13693861 14871184))) (.lf 19573630 19573630)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_96_p8 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24778615 24778615) (.lf 26028076 28332673)) (.spT (.lf 24760337 24760337) (.lf 26015361 28307242))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_96_p9 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13074298 13074298) (.lf 13667070 14867292)) (.spT (.lf 13063704 13063704) (.lf 13667070 14840441))) (.lf 19554119 19554119)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_96_p10 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13053142 13053142) (.lf 13673881 14847582)) (.spT (.lf 13042611 13042611) (.lf 13647069 14820771))) (.lf 19534752 19534752)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_96_p11 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24742217 24742217) (.lf 26002683 28286039)) (.spT (.lf 24724256 24724256) (.lf 25989986 28273342))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_96 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13203924 13203924) (.lf 13794594 14997929)) (.spT (.lf 13192942 13192942) (.lf 13781084 14991174))) (.lf 19673384 19673384)) (.spT (.spC (.spT (.lf 13181994 13181994) (.lf 13767665 14976808)) (.spT (.lf 13171078 13171078) (.lf 13760916 14970059))) (.lf 19653136 19653136))) (.spC (.spT (.lf 24853348 24853348) (.lf 26091727 28418287)) (.spT (.lf 24834420 24834420) (.lf 26066222 28392782)))) (.spT (.spC (.spT (.spC (.spT (.lf 13160195 13160195) (.lf 13754217 14961808)) (.spT (.lf 13149345 13149345) (.lf 13740732 14948323))) (.lf 19633038 19633038)) (.spT (.spC (.spT (.lf 13138528 13138528) (.lf 13734118 14935288)) (.spT (.lf 13127742 13127742) (.lf 13720653 14915091))) (.lf 19613088 19613088))) (.spC (.spT (.lf 24815655 24815655) (.lf 26053544 28369122)) (.spT (.lf 24797054 24797054) (.lf 26040810 28343654))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13116989 13116989) (.lf 13713954 14905668)) (.spT (.lf 13106269 13106269) (.lf 13720679 14905668))) (.lf 19593286 19593286)) (.spT (.spC (.spT (.lf 13095580 13095580) (.lf 13693861 14884622)) (.spT (.lf 13084923 13084923) (.lf 13693861 14871184))) (.lf 19573630 19573630))) (.spC (.spT (.lf 24778615 24778615) (.lf 26028076 28332673)) (.spT (.lf 24760337 24760337) (.lf 26015361 28307242)))) (.spT (.spC (.spT (.spC (.spT (.lf 13074298 13074298) (.lf 13667070 14867292)) (.spT (.lf 13063704 13063704) (.lf 13667070 14840441))) (.lf 19554119 19554119)) (.spT (.spC (.spT (.lf 13053142 13053142) (.lf 13673881 14847582)) (.spT (.lf 13042611 13042611) (.lf 13647069 14820771))) (.lf 19534752 19534752))) (.spC (.spT (.lf 24742217 24742217) (.lf 26002683 28286039)) (.spT (.lf 24724256 24724256) (.lf 25989986 28273342)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩) (by decide +kernel) c4_B2a_sub_96_p0 c4_B2a_sub_96_p1) c4_B2a_sub_96_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩) (by decide +kernel) c4_B2a_sub_96_p3 c4_B2a_sub_96_p4) c4_B2a_sub_96_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩) (by decide +kernel) c4_B2a_sub_96_p6 c4_B2a_sub_96_p7) c4_B2a_sub_96_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩) (by decide +kernel) c4_B2a_sub_96_p9 c4_B2a_sub_96_p10) c4_B2a_sub_96_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14244814 15604950) (.lf 20207648 20207648)) (.spT (.lf 14230917 15574924) (.lf 20183406 20183406))) (.spC (.spT (.lf 25360653 25360653) (.lf 26502131 28993474)) (.spT (.lf 25337343 25337343) (.lf 26476250 28954652)))) (.spT (.spC (.spT (.lf 14217033 15551615) (.lf 20159348 20159348)) (.spT (.lf 14203163 15537935) (.lf 20135471 20135471))) (.spC (.spT (.lf 25314234 25314234) (.lf 26463360 28930316)) (.spT (.lf 25291324 25291324) (.lf 26437530 28904485))))) (.spC (.spT (.spC (.spT (.lf 14175422 15511809) (.lf 20111774 20111774)) (.spT (.lf 14154647 15483188) (.lf 20088256 20088256))) (.spC (.spT (.lf 25268612 25268612) (.lf 26424577 28882685)) (.spT (.lf 25246095 25246095) (.lf 26411681 28856893)))) (.spT (.spC (.spT (.lf 14140851 15459968) (.lf 20064914 20064914)) (.spT (.lf 14127028 15446335) (.lf 20041749 20041749))) (.spC (.spT (.lf 25223772 25223772) (.lf 26385888 28832558)) (.spT (.lf 25201642 25201642) (.lf 26373017 28806815)))))) (.spC (.spC (.spT (.spC (.spT (.lf 14106361 15418739) (.lf 20018757 20018757)) (.spT (.lf 14085667 15390230) (.lf 19995937 19995937))) (.spC (.spT (.lf 25179702 25179702) (.lf 26347248 28780140)) (.spT (.lf 25157951 25157951) (.lf 26334402 28754448)))) (.spT (.spC (.spT (.lf 14069379 15367642) (.lf 19973288 19973288)) (.spT (.lf 14055679 15289656) (.lf 19950809 19950809))) (.spC (.spT (.lf 25136388 25136388) (.lf 26315275 28730224)) (.spT (.lf 25115011 25115011) (.lf 26302413 28704500))))) (.spC (.spT (.spC (.spT (.lf 14035130 15265354) (.lf 19928499 19928499)) (.spT (.lf 14021450 15251926) (.lf 19906354 19906354))) (.spC (.spT (.lf 25093818 25093818) (.lf 26276802 28683051)) (.spT (.lf 25072808 25072808) (.lf 26263959 28657365)))) (.spT (.spC (.spT (.lf 14000905 15222202) (.lf 19884376 19884376)) (.spT (.spC (.lf 13987252 15200784) (.lf 13987252 15200784)) (.lf 19862561 19862561))) (.spC (.spT (.lf 25051980 25051980) (.lf 26251141 28633225)) (.spT (.lf 25031331 25031331) (.lf 26225505 28607589))))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 13966970 15179198) (.lf 13939691 15186018)) (.lf 19840908 19840908)) (.spT (.spC (.lf 13946520 15159124) (.spT (.lf 13349754 13349754) (.lf 13919281 15159124))) (.lf 19819417 19819417))) (.spC (.spT (.lf 25010861 25010861) (.lf 26213076 28596956)) (.spT (.lf 24990568 24990568) (.lf 26187478 28571358)))) (.spT (.spC (.spT (.spC (.spT (.lf 13338330 13338330) (.lf 13912505 15150282)) (.spT (.lf 13326941 13326941) (.lf 13905701 15136675))) (.lf 19798086 19798086)) (.spT (.spC (.spT (.lf 13315587 13315587) (.lf 13892122 15127737)) (.spT (.lf 13304267 13304267) (.lf 13878529 15114144))) (.lf 19776913 19776913))) (.spC (.spT (.lf 24970450 24970450) (.lf 26174703 28544897)) (.spT (.lf 24950506 24950506) (.lf 26161929 28519348))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13292982 13292982) (.lf 13871752 15098715)) (.spT (.lf 13281731 13281731) (.lf 13858179 15085142))) (.lf 19755898 19755898)) (.spT (.spC (.spT (.lf 13270514 13270514) (.lf 13844632 15069423)) (.spT (.lf 13259332 13259332) (.lf 13844632 15062643))) (.lf 19735039 19735039))) (.spC (.spT (.lf 24930735 24930735) (.lf 26149080 28500219)) (.spT (.lf 24911135 24911135) (.lf 26136324 28474708)))) (.spT (.spC (.spT (.spC (.spT (.lf 13248183 13248183) (.lf 13831138 15053857)) (.spT (.lf 13237068 13237068) (.lf 13817592 15040310))) (.lf 19714334 19714334)) (.spT (.spC (.spT (.lf 13225986 13225986) (.lf 13817618 15027013)) (.spT (.lf 13214938 13214938) (.lf 13804085 15013479))) (.lf 19693783 19693783))) (.spC (.spT (.lf 24891705 24891705) (.lf 26117052 28454673)) (.spT (.lf 24872443 24872443) (.lf 26104281 28429131)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13203924 13203924) (.lf 13794594 14997929)) (.spT (.lf 13192942 13192942) (.lf 13781084 14991174))) (.lf 19673384 19673384)) (.spT (.spC (.spT (.lf 13181994 13181994) (.lf 13767665 14976808)) (.spT (.lf 13171078 13171078) (.lf 13760916 14970059))) (.lf 19653136 19653136))) (.spC (.spT (.lf 24853348 24853348) (.lf 26091727 28418287)) (.spT (.lf 24834420 24834420) (.lf 26066222 28392782)))) (.spT (.spC (.spT (.spC (.spT (.lf 13160195 13160195) (.lf 13754217 14961808)) (.spT (.lf 13149345 13149345) (.lf 13740732 14948323))) (.lf 19633038 19633038)) (.spT (.spC (.spT (.lf 13138528 13138528) (.lf 13734118 14935288)) (.spT (.lf 13127742 13127742) (.lf 13720653 14915091))) (.lf 19613088 19613088))) (.spC (.spT (.lf 24815655 24815655) (.lf 26053544 28369122)) (.spT (.lf 24797054 24797054) (.lf 26040810 28343654))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13116989 13116989) (.lf 13713954 14905668)) (.spT (.lf 13106269 13106269) (.lf 13720679 14905668))) (.lf 19593286 19593286)) (.spT (.spC (.spT (.lf 13095580 13095580) (.lf 13693861 14884622)) (.spT (.lf 13084923 13084923) (.lf 13693861 14871184))) (.lf 19573630 19573630))) (.spC (.spT (.lf 24778615 24778615) (.lf 26028076 28332673)) (.spT (.lf 24760337 24760337) (.lf 26015361 28307242)))) (.spT (.spC (.spT (.spC (.spT (.lf 13074298 13074298) (.lf 13667070 14867292)) (.spT (.lf 13063704 13063704) (.lf 13667070 14840441))) (.lf 19554119 19554119)) (.spT (.spC (.spT (.lf 13053142 13053142) (.lf 13673881 14847582)) (.spT (.lf 13042611 13042611) (.lf 13647069 14820771))) (.lf 19534752 19534752))) (.spC (.spT (.lf 24742217 24742217) (.lf 26002683 28286039)) (.spT (.lf 24724256 24724256) (.lf 25989986 28273342)))))) = true) :=
  ⟨c4_B2a_sub_94, c4_B2a_sub_95, c4_B2a_sub_96⟩
