-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:32:22.144864+00:00
-- url     : https://prove2.me/submissions/30c485b0-ffe0-412a-9df9-63569a4474ab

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

private theorem c4_B1a_sub_62_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10342431 10342431) (.lf 11386198 12017662)) (.spT (.lf 10327114 10327114) (.lf 11375100 12006565))) (.lf 16689163 17628413)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_62_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10311863 10311863) (.lf 11363937 11985194)) (.spT (.lf 10296679 10296679) (.lf 11347324 11974118))) (.lf 16711327 17650255)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_62_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22676305 22676305) (.lf 24680493 26097929)) (.spT (.lf 22657041 22657041) (.lf 24680493 26097929))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_62_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10281560 10281560) (.lf 11330710 11952883)) (.spT (.lf 10266508 10266508) (.lf 11319655 11941828))) (.lf 16678719 17617944)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_62_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10251521 10251521) (.lf 11308514 11930987)) (.spT (.lf 10236598 10236598) (.lf 11297482 11914438))) (.lf 16700625 17584951)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_62_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22638023 22638023) (.lf 24656367 26073167)) (.spT (.lf 22619248 22619248) (.lf 24632336 26049135))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_62_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10221740 10221740) (.lf 11280873 11900331)) (.spT (.lf 10206946 10206946) (.lf 11269856 11883807))) (.lf 16621576 17551491)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_62_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10192216 10192216) (.lf 11253364 11867612)) (.spT (.lf 10177549 10177549) (.lf 11236871 11851119))) (.lf 16589144 17518740)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_62_p8 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22600712 22600712) (.lf 24632289 26039017)) (.spT (.lf 22582413 22582413) (.lf 24608304 26015032))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_62_p9 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10162944 10162944) (.lf 11225919 11839768)) (.spT (.lf 10148402 10148402) (.lf 11214946 11823308))) (.lf 16611059 17490844)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_62_p10 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10133922 10133922) (.lf 11203972 11812653)) (.spT (.lf 10119504 10119504) (.lf 11182068 11790749))) (.lf 16578584 17458156)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_62_p11 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22564347 22564347) (.lf 24599609 26008374)) (.spT (.lf 22546511 22546511) (.lf 24587604 25984362))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_62 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10342431 10342431) (.lf 11386198 12017662)) (.spT (.lf 10327114 10327114) (.lf 11375100 12006565))) (.lf 16689163 17628413)) (.spT (.spC (.spT (.lf 10311863 10311863) (.lf 11363937 11985194)) (.spT (.lf 10296679 10296679) (.lf 11347324 11974118))) (.lf 16711327 17650255))) (.spC (.spT (.lf 22676305 22676305) (.lf 24680493 26097929)) (.spT (.lf 22657041 22657041) (.lf 24680493 26097929)))) (.spT (.spC (.spT (.spC (.spT (.lf 10281560 10281560) (.lf 11330710 11952883)) (.spT (.lf 10266508 10266508) (.lf 11319655 11941828))) (.lf 16678719 17617944)) (.spT (.spC (.spT (.lf 10251521 10251521) (.lf 11308514 11930987)) (.spT (.lf 10236598 10236598) (.lf 11297482 11914438))) (.lf 16700625 17584951))) (.spC (.spT (.lf 22638023 22638023) (.lf 24656367 26073167)) (.spT (.lf 22619248 22619248) (.lf 24632336 26049135))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10221740 10221740) (.lf 11280873 11900331)) (.spT (.lf 10206946 10206946) (.lf 11269856 11883807))) (.lf 16621576 17551491)) (.spT (.spC (.spT (.lf 10192216 10192216) (.lf 11253364 11867612)) (.spT (.lf 10177549 10177549) (.lf 11236871 11851119))) (.lf 16589144 17518740))) (.spC (.spT (.lf 22600712 22600712) (.lf 24632289 26039017)) (.spT (.lf 22582413 22582413) (.lf 24608304 26015032)))) (.spT (.spC (.spT (.spC (.spT (.lf 10162944 10162944) (.lf 11225919 11839768)) (.spT (.lf 10148402 10148402) (.lf 11214946 11823308))) (.lf 16611059 17490844)) (.spT (.spC (.spT (.lf 10133922 10133922) (.lf 11203972 11812653)) (.spT (.lf 10119504 10119504) (.lf 11182068 11790749))) (.lf 16578584 17458156))) (.spC (.spT (.lf 22564347 22564347) (.lf 24599609 26008374)) (.spT (.lf 22546511 22546511) (.lf 24587604 25984362)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩) (by decide +kernel) c4_B1a_sub_62_p0 c4_B1a_sub_62_p1) c4_B1a_sub_62_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩) (by decide +kernel) c4_B1a_sub_62_p3 c4_B1a_sub_62_p4) c4_B1a_sub_62_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩) (by decide +kernel) c4_B1a_sub_62_p6 c4_B1a_sub_62_p7) c4_B1a_sub_62_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩) (by decide +kernel) c4_B1a_sub_62_p9 c4_B1a_sub_62_p10) c4_B1a_sub_62_p11)))

private theorem c4_B1a_sub_63_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10105147 10105147) (.lf 11171035 11778045)) (.spT (.lf 10090850 10090850) (.lf 11160147 11767157))) (.lf 16507399 17428256)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_63_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10076615 10076615) (.lf 11149302 11756606)) (.spT (.lf 10062439 10062439) (.lf 11133002 11740306))) (.spC (.lf 16529300 17503859) (.lf 16513159 17423150))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_63_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22528902 22528902) (.lf 24578609 25974667)) (.spT (.lf 22511518 22511518) (.lf 24554583 25950641))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_63_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10048323 10048323) (.lf 11122119 11723531)) (.spT (.lf 10034266 10034266) (.lf 11111268 11712680))) (.spC (.lf 16505088 17473216) (.lf 16488969 17400684))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_63_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10020268 10020268) (.lf 11095032 11695356)) (.spT (.lf 10006329 10006329) (.lf 11084197 11679103))) (.spC (.lf 16480969 17442056) (.lf 16464874 17369630))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_63_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22494356 22494356) (.lf 24542641 25938066)) (.spT (.lf 22477412 22477412) (.lf 24530651 25926077))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_63_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9992448 9992448) (.lf 11067989 11667768)) (.spT (.lf 9978624 9978624) (.lf 11051768 11651548))) (.spC (.lf 16448831 17414077) (.lf 16448831 17349824))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_63_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9964859 9964859) (.lf 11046385 11640986)) (.spT (.lf 9951150 9951150) (.lf 11035587 11630188))) (.spC (.lf 16440787 17341559) (.lf 16424748 17325520))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_63_p8 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22460684 22460684) (.lf 24518708 25904330)) (.spT (.lf 22444169 22444169) (.lf 24506736 25892358))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_63_p9 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9937499 9937499) (.lf 11024831 11612325)) (.spT (.lf 9923904 9923904) (.lf 11003277 11601548))) (.spC (.spT (.lf 15490575 15490575) (.lf 16424716 17323172)) (.spT (.lf 15479422 15479422) (.lf 16408708 17307164)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_63_p10 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9910364 9910364) (.lf 10997899 11585707)) (.spT (.lf 9896881 9896881) (.lf 10981765 11569573))) (.spC (.lf 16360651 17322722) (.spT (.lf 15457279 15457279) (.lf 16392605 17290768)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_63_p11 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22427865 22427865) (.lf 24494764 25882370)) (.spT (.lf 22411768 22411768) (.lf 24482816 25858473))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_63 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10105147 10105147) (.lf 11171035 11778045)) (.spT (.lf 10090850 10090850) (.lf 11160147 11767157))) (.lf 16507399 17428256)) (.spT (.spC (.spT (.lf 10076615 10076615) (.lf 11149302 11756606)) (.spT (.lf 10062439 10062439) (.lf 11133002 11740306))) (.spC (.lf 16529300 17503859) (.lf 16513159 17423150)))) (.spC (.spT (.lf 22528902 22528902) (.lf 24578609 25974667)) (.spT (.lf 22511518 22511518) (.lf 24554583 25950641)))) (.spT (.spC (.spT (.spC (.spT (.lf 10048323 10048323) (.lf 11122119 11723531)) (.spT (.lf 10034266 10034266) (.lf 11111268 11712680))) (.spC (.lf 16505088 17473216) (.lf 16488969 17400684))) (.spT (.spC (.spT (.lf 10020268 10020268) (.lf 11095032 11695356)) (.spT (.lf 10006329 10006329) (.lf 11084197 11679103))) (.spC (.lf 16480969 17442056) (.lf 16464874 17369630)))) (.spC (.spT (.lf 22494356 22494356) (.lf 24542641 25938066)) (.spT (.lf 22477412 22477412) (.lf 24530651 25926077))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9992448 9992448) (.lf 11067989 11667768)) (.spT (.lf 9978624 9978624) (.lf 11051768 11651548))) (.spC (.lf 16448831 17414077) (.lf 16448831 17349824))) (.spT (.spC (.spT (.lf 9964859 9964859) (.lf 11046385 11640986)) (.spT (.lf 9951150 9951150) (.lf 11035587 11630188))) (.spC (.lf 16440787 17341559) (.lf 16424748 17325520)))) (.spC (.spT (.lf 22460684 22460684) (.lf 24518708 25904330)) (.spT (.lf 22444169 22444169) (.lf 24506736 25892358)))) (.spT (.spC (.spT (.spC (.spT (.lf 9937499 9937499) (.lf 11024831 11612325)) (.spT (.lf 9923904 9923904) (.lf 11003277 11601548))) (.spC (.spT (.lf 15490575 15490575) (.lf 16424716 17323172)) (.spT (.lf 15479422 15479422) (.lf 16408708 17307164)))) (.spT (.spC (.spT (.lf 9910364 9910364) (.lf 10997899 11585707)) (.spT (.lf 9896881 9896881) (.lf 10981765 11569573))) (.spC (.lf 16360651 17322722) (.spT (.lf 15457279 15457279) (.lf 16392605 17290768))))) (.spC (.spT (.lf 22427865 22427865) (.lf 24494764 25882370)) (.spT (.lf 22411768 22411768) (.lf 24482816 25858473)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩) (by decide +kernel) c4_B1a_sub_63_p0 c4_B1a_sub_63_p1) c4_B1a_sub_63_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩) (by decide +kernel) c4_B1a_sub_63_p3 c4_B1a_sub_63_p4) c4_B1a_sub_63_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩) (by decide +kernel) c4_B1a_sub_63_p6 c4_B1a_sub_63_p7) c4_B1a_sub_63_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩) (by decide +kernel) c4_B1a_sub_63_p9 c4_B1a_sub_63_p10) c4_B1a_sub_63_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10342431 10342431) (.lf 11386198 12017662)) (.spT (.lf 10327114 10327114) (.lf 11375100 12006565))) (.lf 16689163 17628413)) (.spT (.spC (.spT (.lf 10311863 10311863) (.lf 11363937 11985194)) (.spT (.lf 10296679 10296679) (.lf 11347324 11974118))) (.lf 16711327 17650255))) (.spC (.spT (.lf 22676305 22676305) (.lf 24680493 26097929)) (.spT (.lf 22657041 22657041) (.lf 24680493 26097929)))) (.spT (.spC (.spT (.spC (.spT (.lf 10281560 10281560) (.lf 11330710 11952883)) (.spT (.lf 10266508 10266508) (.lf 11319655 11941828))) (.lf 16678719 17617944)) (.spT (.spC (.spT (.lf 10251521 10251521) (.lf 11308514 11930987)) (.spT (.lf 10236598 10236598) (.lf 11297482 11914438))) (.lf 16700625 17584951))) (.spC (.spT (.lf 22638023 22638023) (.lf 24656367 26073167)) (.spT (.lf 22619248 22619248) (.lf 24632336 26049135))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10221740 10221740) (.lf 11280873 11900331)) (.spT (.lf 10206946 10206946) (.lf 11269856 11883807))) (.lf 16621576 17551491)) (.spT (.spC (.spT (.lf 10192216 10192216) (.lf 11253364 11867612)) (.spT (.lf 10177549 10177549) (.lf 11236871 11851119))) (.lf 16589144 17518740))) (.spC (.spT (.lf 22600712 22600712) (.lf 24632289 26039017)) (.spT (.lf 22582413 22582413) (.lf 24608304 26015032)))) (.spT (.spC (.spT (.spC (.spT (.lf 10162944 10162944) (.lf 11225919 11839768)) (.spT (.lf 10148402 10148402) (.lf 11214946 11823308))) (.lf 16611059 17490844)) (.spT (.spC (.spT (.lf 10133922 10133922) (.lf 11203972 11812653)) (.spT (.lf 10119504 10119504) (.lf 11182068 11790749))) (.lf 16578584 17458156))) (.spC (.spT (.lf 22564347 22564347) (.lf 24599609 26008374)) (.spT (.lf 22546511 22546511) (.lf 24587604 25984362)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10105147 10105147) (.lf 11171035 11778045)) (.spT (.lf 10090850 10090850) (.lf 11160147 11767157))) (.lf 16507399 17428256)) (.spT (.spC (.spT (.lf 10076615 10076615) (.lf 11149302 11756606)) (.spT (.lf 10062439 10062439) (.lf 11133002 11740306))) (.spC (.lf 16529300 17503859) (.lf 16513159 17423150)))) (.spC (.spT (.lf 22528902 22528902) (.lf 24578609 25974667)) (.spT (.lf 22511518 22511518) (.lf 24554583 25950641)))) (.spT (.spC (.spT (.spC (.spT (.lf 10048323 10048323) (.lf 11122119 11723531)) (.spT (.lf 10034266 10034266) (.lf 11111268 11712680))) (.spC (.lf 16505088 17473216) (.lf 16488969 17400684))) (.spT (.spC (.spT (.lf 10020268 10020268) (.lf 11095032 11695356)) (.spT (.lf 10006329 10006329) (.lf 11084197 11679103))) (.spC (.lf 16480969 17442056) (.lf 16464874 17369630)))) (.spC (.spT (.lf 22494356 22494356) (.lf 24542641 25938066)) (.spT (.lf 22477412 22477412) (.lf 24530651 25926077))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9992448 9992448) (.lf 11067989 11667768)) (.spT (.lf 9978624 9978624) (.lf 11051768 11651548))) (.spC (.lf 16448831 17414077) (.lf 16448831 17349824))) (.spT (.spC (.spT (.lf 9964859 9964859) (.lf 11046385 11640986)) (.spT (.lf 9951150 9951150) (.lf 11035587 11630188))) (.spC (.lf 16440787 17341559) (.lf 16424748 17325520)))) (.spC (.spT (.lf 22460684 22460684) (.lf 24518708 25904330)) (.spT (.lf 22444169 22444169) (.lf 24506736 25892358)))) (.spT (.spC (.spT (.spC (.spT (.lf 9937499 9937499) (.lf 11024831 11612325)) (.spT (.lf 9923904 9923904) (.lf 11003277 11601548))) (.spC (.spT (.lf 15490575 15490575) (.lf 16424716 17323172)) (.spT (.lf 15479422 15479422) (.lf 16408708 17307164)))) (.spT (.spC (.spT (.lf 9910364 9910364) (.lf 10997899 11585707)) (.spT (.lf 9896881 9896881) (.lf 10981765 11569573))) (.spC (.lf 16360651 17322722) (.spT (.lf 15457279 15457279) (.lf 16392605 17290768))))) (.spC (.spT (.lf 22427865 22427865) (.lf 24494764 25882370)) (.spT (.lf 22411768 22411768) (.lf 24482816 25858473)))))) = true) :=
  ⟨c4_B1a_sub_62, c4_B1a_sub_63⟩
