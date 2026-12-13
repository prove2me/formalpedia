-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P07_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:20:35.209337+00:00
-- url     : https://prove2.me/submissions/c6b2d15c-2734-4ff1-bc8b-d541380ecbd9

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

private theorem c4_B0a_sub_107_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10599412 10599412) (.lf 13091828 13091828)) (.spT (.lf 10583447 10583447) (.lf 13075310 13075310))) (.spC (.spT (.lf 15584245 15584245) (.lf 16776161 16882498)) (.spT (.lf 15567173 15567173) (.lf 16759754 16866091)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_107_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10567554 10567554) (.lf 13058870 13058870)) (.spT (.lf 10551733 10551733) (.lf 13042508 13042508))) (.spC (.spT (.lf 15550186 15550186) (.lf 16743427 16849716)) (.spT (.lf 15533284 15533284) (.lf 16727052 16833341)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_107_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21806045 21806045) (.lf 26790323 26790323)) (.spT (.lf 21769336 21769336) (.lf 26751426 26751426))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_107_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10535984 10535984) (.lf 13026225 13026225)) (.spT (.lf 10520306 10520306) (.lf 13010018 13010018))) (.spC (.spT (.lf 15516465 15516465) (.lf 16707472 16815949)) (.spT (.lf 15499730 15499730) (.lf 16691172 16799649)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_107_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10504698 10504698) (.lf 12993888 12993888)) (.spT (.lf 10489160 10489160) (.lf 12977835 12977835))) (.spC (.spT (.lf 15483078 15483078) (.lf 16674812 16783241)) (.spT (.lf 15466509 15466509) (.lf 16658552 16766981)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_107_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21733027 21733027) (.lf 26712978 26712978)) (.spT (.lf 21697112 21697112) (.lf 26674975 26674975))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_107_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10473692 10473692) (.lf 12961857 12961857)) (.spT (.lf 10458294 10458294) (.lf 12945954 12945954))) (.spC (.spT (.lf 15450021 15450021) (.lf 16637459 16742698)) (.spT (.lf 15433614 15433614) (.lf 16621212 16726451)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_107_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10442964 10442964) (.lf 12930126 12930126)) (.spT (.lf 10427702 10427702) (.lf 12914372 12914372))) (.spC (.spT (.lf 15417288 15417288) (.lf 16604941 16711348)) (.spT (.lf 15401043 15401043) (.lf 16588717 16695125)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_107_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21661586 21661586) (.lf 26637409 26637409)) (.spT (.lf 21626445 21626445) (.lf 26600276 26600276))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_107_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10412508 10412508) (.lf 12898692 12898692)) (.spT (.lf 10397382 10397382) (.lf 12883086 12883086))) (.spC (.spT (.lf 15384877 15384877) (.lf 16572576 16677880)) (.spT (.lf 15368790 15368790) (.lf 16556400 16661704)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_107_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10382322 10382322) (.lf 12867552 12867552)) (.spT (.lf 10367329 10367329) (.lf 12852091 12852091))) (.spC (.spT (.lf 15352782 15352782) (.lf 16540129 16645401)) (.spT (.lf 15336852 15336852) (.lf 16523984 16629257)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_107_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21591683 21591683) (.lf 26563570 26563570)) (.spT (.lf 21557295 21557295) (.lf 26527285 26527285))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_107 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10599412 10599412) (.lf 13091828 13091828)) (.spT (.lf 10583447 10583447) (.lf 13075310 13075310))) (.spC (.spT (.lf 15584245 15584245) (.lf 16776161 16882498)) (.spT (.lf 15567173 15567173) (.lf 16759754 16866091)))) (.spT (.spC (.spT (.lf 10567554 10567554) (.lf 13058870 13058870)) (.spT (.lf 10551733 10551733) (.lf 13042508 13042508))) (.spC (.spT (.lf 15550186 15550186) (.lf 16743427 16849716)) (.spT (.lf 15533284 15533284) (.lf 16727052 16833341))))) (.spC (.spT (.lf 21806045 21806045) (.lf 26790323 26790323)) (.spT (.lf 21769336 21769336) (.lf 26751426 26751426)))) (.spT (.spC (.spT (.spC (.spT (.lf 10535984 10535984) (.lf 13026225 13026225)) (.spT (.lf 10520306 10520306) (.lf 13010018 13010018))) (.spC (.spT (.lf 15516465 15516465) (.lf 16707472 16815949)) (.spT (.lf 15499730 15499730) (.lf 16691172 16799649)))) (.spT (.spC (.spT (.lf 10504698 10504698) (.lf 12993888 12993888)) (.spT (.lf 10489160 10489160) (.lf 12977835 12977835))) (.spC (.spT (.lf 15483078 15483078) (.lf 16674812 16783241)) (.spT (.lf 15466509 15466509) (.lf 16658552 16766981))))) (.spC (.spT (.lf 21733027 21733027) (.lf 26712978 26712978)) (.spT (.lf 21697112 21697112) (.lf 26674975 26674975))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10473692 10473692) (.lf 12961857 12961857)) (.spT (.lf 10458294 10458294) (.lf 12945954 12945954))) (.spC (.spT (.lf 15450021 15450021) (.lf 16637459 16742698)) (.spT (.lf 15433614 15433614) (.lf 16621212 16726451)))) (.spT (.spC (.spT (.lf 10442964 10442964) (.lf 12930126 12930126)) (.spT (.lf 10427702 10427702) (.lf 12914372 12914372))) (.spC (.spT (.lf 15417288 15417288) (.lf 16604941 16711348)) (.spT (.lf 15401043 15401043) (.lf 16588717 16695125))))) (.spC (.spT (.lf 21661586 21661586) (.lf 26637409 26637409)) (.spT (.lf 21626445 21626445) (.lf 26600276 26600276)))) (.spT (.spC (.spT (.spC (.spT (.lf 10412508 10412508) (.lf 12898692 12898692)) (.spT (.lf 10397382 10397382) (.lf 12883086 12883086))) (.spC (.spT (.lf 15384877 15384877) (.lf 16572576 16677880)) (.spT (.lf 15368790 15368790) (.lf 16556400 16661704)))) (.spT (.spC (.spT (.lf 10382322 10382322) (.lf 12867552 12867552)) (.spT (.lf 10367329 10367329) (.lf 12852091 12852091))) (.spC (.spT (.lf 15352782 15352782) (.lf 16540129 16645401)) (.spT (.lf 15336852 15336852) (.lf 16523984 16629257))))) (.spC (.spT (.lf 21591683 21591683) (.lf 26563570 26563570)) (.spT (.lf 21557295 21557295) (.lf 26527285 26527285)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩) (by decide +kernel) c4_B0a_sub_107_p0 c4_B0a_sub_107_p1) c4_B0a_sub_107_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩) (by decide +kernel) c4_B0a_sub_107_p3 c4_B0a_sub_107_p4) c4_B0a_sub_107_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩) (by decide +kernel) c4_B0a_sub_107_p6 c4_B0a_sub_107_p7) c4_B0a_sub_107_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩) (by decide +kernel) c4_B0a_sub_107_p9 c4_B0a_sub_107_p10) c4_B0a_sub_107_p11)))

private theorem c4_B0a_sub_108_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10352402 10352402) (.lf 12836701 12836701)) (.spT (.lf 10306439 10354862) (.lf 12821383 12821383))) (.spC (.spT (.lf 15321000 15321000) (.lf 16520309 16618673)) (.spT (.lf 15305225 15305225) (.lf 16496157 16602571)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_108_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spC (.spT (.spC (.lf 10291376 10357942) (.lf 10291376 10357942)) (.lf 12806136 12806136)) (.spT (.spC (.lf 10276294 10342859) (.lf 10276294 10342859)) (.lf 12790959 12790959))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_108_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15289526 15289526) (.lf 16472036 16577202)) (.spT (.lf 15273904 15273904) (.lf 16464001 16569167))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_108_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21523277 21523277) (.lf 26491416 26491416)) (.spT (.lf 21489624 21489624) (.lf 26455958 26455958))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_108_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spC (.spT (.spC (.lf 10266268 10314987) (.lf 10266268 10314987)) (.lf 12775852 12775852)) (.spT (.spC (.lf 10251222 10299974) (.lf 10251222 10299974)) (.lf 12760815 12760815))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_108_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15258358 15258358) (.lf 16443086 16552776)) (.spT (.lf 15242886 15242886) (.lf 16427028 16536718))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_108_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spC (.spT (.spC (.lf 10241231 10287269) (.lf 10260581 10260581)) (.lf 12745848 12745848)) (.spT (.spC (.lf 10221209 10279675) (.lf 10216218 10274684)) (.lf 12730949 12730949))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_108_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15227490 15227490) (.lf 16411002 16519436)) (.spT (.lf 15212167 15212167) (.lf 16394975 16503410))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_108_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21456331 21456331) (.lf 26420905 26420905)) (.spT (.lf 21423393 21423393) (.lf 26386252 26386252))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_108 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10352402 10352402) (.lf 12836701 12836701)) (.spT (.lf 10306439 10354862) (.lf 12821383 12821383))) (.spC (.spT (.lf 15321000 15321000) (.lf 16520309 16618673)) (.spT (.lf 15305225 15305225) (.lf 16496157 16602571)))) (.spT (.spC (.spT (.spC (.lf 10291376 10357942) (.lf 10291376 10357942)) (.lf 12806136 12806136)) (.spT (.spC (.lf 10276294 10342859) (.lf 10276294 10342859)) (.lf 12790959 12790959))) (.spC (.spT (.lf 15289526 15289526) (.lf 16472036 16577202)) (.spT (.lf 15273904 15273904) (.lf 16464001 16569167))))) (.spC (.spT (.lf 21523277 21523277) (.lf 26491416 26491416)) (.spT (.lf 21489624 21489624) (.lf 26455958 26455958)))) (.spT (.spC (.spT (.spC (.spT (.spC (.lf 10266268 10314987) (.lf 10266268 10314987)) (.lf 12775852 12775852)) (.spT (.spC (.lf 10251222 10299974) (.lf 10251222 10299974)) (.lf 12760815 12760815))) (.spC (.spT (.lf 15258358 15258358) (.lf 16443086 16552776)) (.spT (.lf 15242886 15242886) (.lf 16427028 16536718)))) (.spT (.spC (.spT (.spC (.lf 10241231 10287269) (.lf 10260581 10260581)) (.lf 12745848 12745848)) (.spT (.spC (.lf 10221209 10279675) (.lf 10216218 10274684)) (.lf 12730949 12730949))) (.spC (.spT (.lf 15227490 15227490) (.lf 16411002 16519436)) (.spT (.lf 15212167 15212167) (.lf 16394975 16503410))))) (.spC (.spT (.lf 21456331 21456331) (.lf 26420905 26420905)) (.spT (.lf 21423393 21423393) (.lf 26386252 26386252))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩) (by decide +kernel) c4_B0a_sub_108_p0 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) c4_B0a_sub_108_p1 c4_B0a_sub_108_p2)) c4_B0a_sub_108_p3) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) c4_B0a_sub_108_p4 c4_B0a_sub_108_p5) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) c4_B0a_sub_108_p6 c4_B0a_sub_108_p7)) c4_B0a_sub_108_p8))

private theorem c4_B0a_sub_109_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216506081695377612989486071808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9618688 9618688) (.lf 10207608 10269707)) (.spT (.lf 9611549 9611549) (.lf 10202621 10259734))) (.lf 12716118 12716118)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_109_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216506081695377612989486071808, 0, true⟩ ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9604426 9604426) (.lf 10192699 10254805)) (.spT (.lf 9597317 9597317) (.lf 10187719 10244847))) (.lf 12701355 12701355)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_109_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15196919 15196919) (.lf 16386997 16495530)) (.spT (.lf 15181743 15181743) (.lf 16363004 16471537))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_109_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spC (.spT (.spC (.lf 10165381 10232521) (.spT (.lf 9583145 9583145) (.lf 10175308 10232521))) (.lf 12686660 12686660)) (.spT (.spC (.lf 10150534 10217674) (.spT (.lf 9569034 9569034) (.lf 10160446 10217674))) (.lf 12672031 12672031))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_109_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15166641 15166641) (.lf 16354987 16463473)) (.spT (.lf 15151611 15151611) (.lf 16339031 16447517))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_109_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21390807 21390807) (.lf 26351995 26351995)) (.spT (.lf 21358567 21358567) (.lf 26318127 26318127))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_109_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216583452947832949256667267072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9562001 9562001) (.lf 10150519 10207935)) (.spT (.lf 9554982 9554982) (.lf 10145568 10202983))) (.lf 12657469 12657469)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_109_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216583452947832949256667267072, 0, true⟩ ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9547979 9547979) (.lf 10140631 10198061)) (.spT (.lf 9540990 9540990) (.lf 10130742 10188172))) (.lf 12642974 12642974)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_109_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15136653 15136653) (.lf 16323091 16431674)) (.spT (.lf 15121766 15121766) (.lf 16307166 16415749))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_109_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423216622138574060617390257864704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9534016 9534016) (.lf 10120786 10181988)) (.spT (.lf 9527057 9527057) (.lf 10115847 10177049))) (.lf 12628544 12628544)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_109_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216622138574060617390257864704, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9520113 9520113) (.lf 10110929 10172138)) (.spT (.lf 9513183 9513183) (.lf 10101065 10162274))) (.lf 12614179 12614179)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_109_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15106951 15106951) (.lf 16294311 16396071)) (.spT (.lf 15092206 15092206) (.lf 16278399 16380159))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_109_p12 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21326670 21326670) (.lf 26284645 26284645)) (.spT (.lf 21295111 21295111) (.lf 26251544 26251544))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_109 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9618688 9618688) (.lf 10207608 10269707)) (.spT (.lf 9611549 9611549) (.lf 10202621 10259734))) (.lf 12716118 12716118)) (.spT (.spC (.spT (.lf 9604426 9604426) (.lf 10192699 10254805)) (.spT (.lf 9597317 9597317) (.lf 10187719 10244847))) (.lf 12701355 12701355))) (.spC (.spT (.lf 15196919 15196919) (.lf 16386997 16495530)) (.spT (.lf 15181743 15181743) (.lf 16363004 16471537)))) (.spT (.spC (.spT (.spC (.lf 10165381 10232521) (.spT (.lf 9583145 9583145) (.lf 10175308 10232521))) (.lf 12686660 12686660)) (.spT (.spC (.lf 10150534 10217674) (.spT (.lf 9569034 9569034) (.lf 10160446 10217674))) (.lf 12672031 12672031))) (.spC (.spT (.lf 15166641 15166641) (.lf 16354987 16463473)) (.spT (.lf 15151611 15151611) (.lf 16339031 16447517))))) (.spC (.spT (.lf 21390807 21390807) (.lf 26351995 26351995)) (.spT (.lf 21358567 21358567) (.lf 26318127 26318127)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9562001 9562001) (.lf 10150519 10207935)) (.spT (.lf 9554982 9554982) (.lf 10145568 10202983))) (.lf 12657469 12657469)) (.spT (.spC (.spT (.lf 9547979 9547979) (.lf 10140631 10198061)) (.spT (.lf 9540990 9540990) (.lf 10130742 10188172))) (.lf 12642974 12642974))) (.spC (.spT (.lf 15136653 15136653) (.lf 16323091 16431674)) (.spT (.lf 15121766 15121766) (.lf 16307166 16415749)))) (.spT (.spC (.spT (.spC (.spT (.lf 9534016 9534016) (.lf 10120786 10181988)) (.spT (.lf 9527057 9527057) (.lf 10115847 10177049))) (.lf 12628544 12628544)) (.spT (.spC (.spT (.lf 9520113 9520113) (.lf 10110929 10172138)) (.spT (.lf 9513183 9513183) (.lf 10101065 10162274))) (.lf 12614179 12614179))) (.spC (.spT (.lf 15106951 15106951) (.lf 16294311 16396071)) (.spT (.lf 15092206 15092206) (.lf 16278399 16380159))))) (.spC (.spT (.lf 21326670 21326670) (.lf 26284645 26284645)) (.spT (.lf 21295111 21295111) (.lf 26251544 26251544))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216506081695377612989486071808, 0, true⟩) (by decide +kernel) c4_B0a_sub_109_p0 c4_B0a_sub_109_p1) c4_B0a_sub_109_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) c4_B0a_sub_109_p3 c4_B0a_sub_109_p4)) c4_B0a_sub_109_p5) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216583452947832949256667267072, 0, true⟩) (by decide +kernel) c4_B0a_sub_109_p6 c4_B0a_sub_109_p7) c4_B0a_sub_109_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216622138574060617390257864704, 0, true⟩) (by decide +kernel) c4_B0a_sub_109_p9 c4_B0a_sub_109_p10) c4_B0a_sub_109_p11)) c4_B0a_sub_109_p12))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10599412 10599412) (.lf 13091828 13091828)) (.spT (.lf 10583447 10583447) (.lf 13075310 13075310))) (.spC (.spT (.lf 15584245 15584245) (.lf 16776161 16882498)) (.spT (.lf 15567173 15567173) (.lf 16759754 16866091)))) (.spT (.spC (.spT (.lf 10567554 10567554) (.lf 13058870 13058870)) (.spT (.lf 10551733 10551733) (.lf 13042508 13042508))) (.spC (.spT (.lf 15550186 15550186) (.lf 16743427 16849716)) (.spT (.lf 15533284 15533284) (.lf 16727052 16833341))))) (.spC (.spT (.lf 21806045 21806045) (.lf 26790323 26790323)) (.spT (.lf 21769336 21769336) (.lf 26751426 26751426)))) (.spT (.spC (.spT (.spC (.spT (.lf 10535984 10535984) (.lf 13026225 13026225)) (.spT (.lf 10520306 10520306) (.lf 13010018 13010018))) (.spC (.spT (.lf 15516465 15516465) (.lf 16707472 16815949)) (.spT (.lf 15499730 15499730) (.lf 16691172 16799649)))) (.spT (.spC (.spT (.lf 10504698 10504698) (.lf 12993888 12993888)) (.spT (.lf 10489160 10489160) (.lf 12977835 12977835))) (.spC (.spT (.lf 15483078 15483078) (.lf 16674812 16783241)) (.spT (.lf 15466509 15466509) (.lf 16658552 16766981))))) (.spC (.spT (.lf 21733027 21733027) (.lf 26712978 26712978)) (.spT (.lf 21697112 21697112) (.lf 26674975 26674975))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10473692 10473692) (.lf 12961857 12961857)) (.spT (.lf 10458294 10458294) (.lf 12945954 12945954))) (.spC (.spT (.lf 15450021 15450021) (.lf 16637459 16742698)) (.spT (.lf 15433614 15433614) (.lf 16621212 16726451)))) (.spT (.spC (.spT (.lf 10442964 10442964) (.lf 12930126 12930126)) (.spT (.lf 10427702 10427702) (.lf 12914372 12914372))) (.spC (.spT (.lf 15417288 15417288) (.lf 16604941 16711348)) (.spT (.lf 15401043 15401043) (.lf 16588717 16695125))))) (.spC (.spT (.lf 21661586 21661586) (.lf 26637409 26637409)) (.spT (.lf 21626445 21626445) (.lf 26600276 26600276)))) (.spT (.spC (.spT (.spC (.spT (.lf 10412508 10412508) (.lf 12898692 12898692)) (.spT (.lf 10397382 10397382) (.lf 12883086 12883086))) (.spC (.spT (.lf 15384877 15384877) (.lf 16572576 16677880)) (.spT (.lf 15368790 15368790) (.lf 16556400 16661704)))) (.spT (.spC (.spT (.lf 10382322 10382322) (.lf 12867552 12867552)) (.spT (.lf 10367329 10367329) (.lf 12852091 12852091))) (.spC (.spT (.lf 15352782 15352782) (.lf 16540129 16645401)) (.spT (.lf 15336852 15336852) (.lf 16523984 16629257))))) (.spC (.spT (.lf 21591683 21591683) (.lf 26563570 26563570)) (.spT (.lf 21557295 21557295) (.lf 26527285 26527285)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10352402 10352402) (.lf 12836701 12836701)) (.spT (.lf 10306439 10354862) (.lf 12821383 12821383))) (.spC (.spT (.lf 15321000 15321000) (.lf 16520309 16618673)) (.spT (.lf 15305225 15305225) (.lf 16496157 16602571)))) (.spT (.spC (.spT (.spC (.lf 10291376 10357942) (.lf 10291376 10357942)) (.lf 12806136 12806136)) (.spT (.spC (.lf 10276294 10342859) (.lf 10276294 10342859)) (.lf 12790959 12790959))) (.spC (.spT (.lf 15289526 15289526) (.lf 16472036 16577202)) (.spT (.lf 15273904 15273904) (.lf 16464001 16569167))))) (.spC (.spT (.lf 21523277 21523277) (.lf 26491416 26491416)) (.spT (.lf 21489624 21489624) (.lf 26455958 26455958)))) (.spT (.spC (.spT (.spC (.spT (.spC (.lf 10266268 10314987) (.lf 10266268 10314987)) (.lf 12775852 12775852)) (.spT (.spC (.lf 10251222 10299974) (.lf 10251222 10299974)) (.lf 12760815 12760815))) (.spC (.spT (.lf 15258358 15258358) (.lf 16443086 16552776)) (.spT (.lf 15242886 15242886) (.lf 16427028 16536718)))) (.spT (.spC (.spT (.spC (.lf 10241231 10287269) (.lf 10260581 10260581)) (.lf 12745848 12745848)) (.spT (.spC (.lf 10221209 10279675) (.lf 10216218 10274684)) (.lf 12730949 12730949))) (.spC (.spT (.lf 15227490 15227490) (.lf 16411002 16519436)) (.spT (.lf 15212167 15212167) (.lf 16394975 16503410))))) (.spC (.spT (.lf 21456331 21456331) (.lf 26420905 26420905)) (.spT (.lf 21423393 21423393) (.lf 26386252 26386252))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9618688 9618688) (.lf 10207608 10269707)) (.spT (.lf 9611549 9611549) (.lf 10202621 10259734))) (.lf 12716118 12716118)) (.spT (.spC (.spT (.lf 9604426 9604426) (.lf 10192699 10254805)) (.spT (.lf 9597317 9597317) (.lf 10187719 10244847))) (.lf 12701355 12701355))) (.spC (.spT (.lf 15196919 15196919) (.lf 16386997 16495530)) (.spT (.lf 15181743 15181743) (.lf 16363004 16471537)))) (.spT (.spC (.spT (.spC (.lf 10165381 10232521) (.spT (.lf 9583145 9583145) (.lf 10175308 10232521))) (.lf 12686660 12686660)) (.spT (.spC (.lf 10150534 10217674) (.spT (.lf 9569034 9569034) (.lf 10160446 10217674))) (.lf 12672031 12672031))) (.spC (.spT (.lf 15166641 15166641) (.lf 16354987 16463473)) (.spT (.lf 15151611 15151611) (.lf 16339031 16447517))))) (.spC (.spT (.lf 21390807 21390807) (.lf 26351995 26351995)) (.spT (.lf 21358567 21358567) (.lf 26318127 26318127)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9562001 9562001) (.lf 10150519 10207935)) (.spT (.lf 9554982 9554982) (.lf 10145568 10202983))) (.lf 12657469 12657469)) (.spT (.spC (.spT (.lf 9547979 9547979) (.lf 10140631 10198061)) (.spT (.lf 9540990 9540990) (.lf 10130742 10188172))) (.lf 12642974 12642974))) (.spC (.spT (.lf 15136653 15136653) (.lf 16323091 16431674)) (.spT (.lf 15121766 15121766) (.lf 16307166 16415749)))) (.spT (.spC (.spT (.spC (.spT (.lf 9534016 9534016) (.lf 10120786 10181988)) (.spT (.lf 9527057 9527057) (.lf 10115847 10177049))) (.lf 12628544 12628544)) (.spT (.spC (.spT (.lf 9520113 9520113) (.lf 10110929 10172138)) (.spT (.lf 9513183 9513183) (.lf 10101065 10162274))) (.lf 12614179 12614179))) (.spC (.spT (.lf 15106951 15106951) (.lf 16294311 16396071)) (.spT (.lf 15092206 15092206) (.lf 16278399 16380159))))) (.spC (.spT (.lf 21326670 21326670) (.lf 26284645 26284645)) (.spT (.lf 21295111 21295111) (.lf 26251544 26251544))))) = true) :=
  ⟨c4_B0a_sub_107, c4_B0a_sub_108, c4_B0a_sub_109⟩
