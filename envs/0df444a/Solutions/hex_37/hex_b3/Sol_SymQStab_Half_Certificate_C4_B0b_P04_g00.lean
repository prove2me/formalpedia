-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:16:25.628904+00:00
-- url     : https://prove2.me/submissions/7cd1da58-a578-4613-b9da-59400355baa7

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_70_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10988713 10988713) (.lf 13626752 13626752)) (.spT (.lf 10969890 10969890) (.lf 13609215 13609215))) (.spC (.spT (.lf 16264791 16264791) (.lf 17464055 17699306)) (.spT (.lf 16248540 16248540) (.lf 17447017 17682268)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_70_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10951159 10951159) (.lf 13591769 13591769)) (.spT (.lf 10932518 10932518) (.lf 13574412 13574412))) (.spC (.spT (.lf 16232379 16232379) (.lf 17438515 17673685)) (.spT (.lf 16216306 16216306) (.lf 17421510 17656680)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_70_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22853359 22853359) (.lf 28130723 28130723)) (.spT (.lf 22827462 22827462) (.lf 28109966 28109966))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_70_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10913968 10913968) (.lf 13557144 13557144)) (.spT (.lf 10895507 10895507) (.lf 13539965 13539965))) (.spC (.spT (.lf 16200320 16200320) (.lf 17404463 17637172)) (.spT (.lf 16184422 16184422) (.lf 17387500 17620208)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_70_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10877136 10877136) (.lf 13522873 13522873)) (.spT (.lf 10858852 10858852) (.lf 13505869 13505869))) (.spC (.spT (.lf 16168611 16168611) (.lf 17378935 17611564)) (.spT (.lf 16152885 16152885) (.lf 17362005 17594634)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_70_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22801903 22801903) (.lf 28089538 28089538)) (.spT (.lf 22776680 22776680) (.lf 28069434 28069434))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_70_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10840657 10840657) (.lf 13488951 13488951)) (.spT (.lf 10822549 10822549) (.lf 13472119 13472119))) (.spC (.spT (.lf 16137244 16137244) (.lf 17343346 17576077)) (.spT (.lf 16121688 16121688) (.lf 17326401 17559131)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_70_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10804527 10804527) (.lf 13455372 13455372)) (.spT (.lf 10786592 10786592) (.lf 13438710 13438710))) (.spC (.spT (.lf 16106216 16106216) (.lf 17317845 17550477)) (.spT (.lf 16090828 16090828) (.lf 17300942 17533573)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_70_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22751785 22751785) (.lf 28049649 28049649)) (.spT (.lf 22727216 22727216) (.lf 28030179 28030179))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_70_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10768741 10768741) (.lf 13422132 13422132)) (.spT (.lf 10750975 10750975) (.lf 13405637 13405637))) (.spC (.spT (.lf 16075522 16075522) (.lf 17285326 17518072)) (.spT (.lf 16060299 16060299) (.lf 17268454 17501200)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_70_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10733294 10733294) (.lf 13389225 13389225)) (.spT (.lf 10715696 10715696) (.lf 13372896 13372896))) (.spC (.spT (.lf 16045157 16045157) (.lf 17260039 17492686)) (.spT (.lf 16030096 16030096) (.lf 17243208 17475855)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_70_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22702966 22702966) (.lf 28011019 28011019)) (.spT (.lf 22679032 22679032) (.lf 27992164 27992164))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_70 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10988713 10988713) (.lf 13626752 13626752)) (.spT (.lf 10969890 10969890) (.lf 13609215 13609215))) (.spC (.spT (.lf 16264791 16264791) (.lf 17464055 17699306)) (.spT (.lf 16248540 16248540) (.lf 17447017 17682268)))) (.spT (.spC (.spT (.lf 10951159 10951159) (.lf 13591769 13591769)) (.spT (.lf 10932518 10932518) (.lf 13574412 13574412))) (.spC (.spT (.lf 16232379 16232379) (.lf 17438515 17673685)) (.spT (.lf 16216306 16216306) (.lf 17421510 17656680))))) (.spC (.spT (.lf 22853359 22853359) (.lf 28130723 28130723)) (.spT (.lf 22827462 22827462) (.lf 28109966 28109966)))) (.spT (.spC (.spT (.spC (.spT (.lf 10913968 10913968) (.lf 13557144 13557144)) (.spT (.lf 10895507 10895507) (.lf 13539965 13539965))) (.spC (.spT (.lf 16200320 16200320) (.lf 17404463 17637172)) (.spT (.lf 16184422 16184422) (.lf 17387500 17620208)))) (.spT (.spC (.spT (.lf 10877136 10877136) (.lf 13522873 13522873)) (.spT (.lf 10858852 10858852) (.lf 13505869 13505869))) (.spC (.spT (.lf 16168611 16168611) (.lf 17378935 17611564)) (.spT (.lf 16152885 16152885) (.lf 17362005 17594634))))) (.spC (.spT (.lf 22801903 22801903) (.lf 28089538 28089538)) (.spT (.lf 22776680 22776680) (.lf 28069434 28069434))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10840657 10840657) (.lf 13488951 13488951)) (.spT (.lf 10822549 10822549) (.lf 13472119 13472119))) (.spC (.spT (.lf 16137244 16137244) (.lf 17343346 17576077)) (.spT (.lf 16121688 16121688) (.lf 17326401 17559131)))) (.spT (.spC (.spT (.lf 10804527 10804527) (.lf 13455372 13455372)) (.spT (.lf 10786592 10786592) (.lf 13438710 13438710))) (.spC (.spT (.lf 16106216 16106216) (.lf 17317845 17550477)) (.spT (.lf 16090828 16090828) (.lf 17300942 17533573))))) (.spC (.spT (.lf 22751785 22751785) (.lf 28049649 28049649)) (.spT (.lf 22727216 22727216) (.lf 28030179 28030179)))) (.spT (.spC (.spT (.spC (.spT (.lf 10768741 10768741) (.lf 13422132 13422132)) (.spT (.lf 10750975 10750975) (.lf 13405637 13405637))) (.spC (.spT (.lf 16075522 16075522) (.lf 17285326 17518072)) (.spT (.lf 16060299 16060299) (.lf 17268454 17501200)))) (.spT (.spC (.spT (.lf 10733294 10733294) (.lf 13389225 13389225)) (.spT (.lf 10715696 10715696) (.lf 13372896 13372896))) (.spC (.spT (.lf 16045157 16045157) (.lf 17260039 17492686)) (.spT (.lf 16030096 16030096) (.lf 17243208 17475855))))) (.spC (.spT (.lf 22702966 22702966) (.lf 28011019 28011019)) (.spT (.lf 22679032 22679032) (.lf 27992164 27992164)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩) (by decide +kernel) c4_B0b_sub_70_p0 c4_B0b_sub_70_p1) c4_B0b_sub_70_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩) (by decide +kernel) c4_B0b_sub_70_p3 c4_B0b_sub_70_p4) c4_B0b_sub_70_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩) (by decide +kernel) c4_B0b_sub_70_p6 c4_B0b_sub_70_p7) c4_B0b_sub_70_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩) (by decide +kernel) c4_B0b_sub_70_p9 c4_B0b_sub_70_p10) c4_B0b_sub_70_p11)))

private theorem c4_B0b_sub_71_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10698181 10698181) (.lf 13356648 13356648)) (.spT (.lf 10680748 10680748) (.lf 13340482 13340482))) (.spC (.spT (.lf 16015116 16015116) (.lf 17226384 17459294)) (.spT (.lf 16000216 16000216) (.lf 17209586 17442496)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_71_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10663397 10663397) (.lf 13324396 13324396)) (.spT (.lf 10646127 10646127) (.lf 13308390 13308390))) (.spC (.spT (.lf 15985395 15985395) (.lf 17201138 17433969)) (.spT (.lf 15970652 15970652) (.lf 17184373 17417204)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_71_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22655408 22655408) (.lf 27973610 27973610)) (.spT (.lf 22632091 22632091) (.lf 27955353 27955353))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_71_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10628938 10628938) (.lf 13292463 13292463)) (.spT (.lf 10611829 10611829) (.lf 13276615 13276615))) (.spC (.spT (.lf 15955988 15955988) (.lf 17174053 17406920)) (.spT (.lf 15941402 15941402) (.lf 17148884 17381750)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_71_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10594799 10594799) (.lf 13260846 13260846)) (.spT (.lf 10577848 10577848) (.lf 13245154 13245154))) (.spC (.spT (.lf 15926893 15926893) (.lf 17140461 17373250)) (.spT (.lf 15912460 15912460) (.lf 17132087 17364876)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_71_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22609076 22609076) (.lf 27937389 27937389)) (.spT (.lf 22586359 22586359) (.lf 27919712 27919712))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_71_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10560976 10560976) (.lf 13229540 13229540)) (.spT (.lf 10544182 10544182) (.lf 13214002 13214002))) (.spC (.spT (.lf 15898104 15898104) (.lf 17116091 17348992)) (.spT (.lf 15883823 15883823) (.lf 17099376 17332277)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_71_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10527465 10527465) (.lf 13198541 13198541)) (.spT (.lf 10510825 10510825) (.lf 13183155 13183155))) (.spC (.spT (.lf 15869617 15869617) (.lf 17091084 17323907)) (.spT (.lf 15855486 15855486) (.lf 17074401 17307225)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_71_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22563935 22563935) (.lf 27902320 27902320)) (.spT (.lf 22541801 22541801) (.lf 27885207 27885207))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_71_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10494261 10494261) (.lf 13167845 13167845)) (.spT (.lf 10477773 10477773) (.lf 13152609 13152609))) (.spC (.spT (.lf 15841428 15841428) (.lf 17065926 17297585)) (.spT (.lf 15827444 15827444) (.lf 17049285 17280943)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_71_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10461360 10461360) (.lf 13137447 13137447)) (.spT (.lf 10445022 10445022) (.lf 13122358 13122358))) (.spC (.spT (.lf 15813533 15813533) (.lf 17032789 17264386)) (.spT (.lf 15799695 15799695) (.lf 17024484 17256081)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_71_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22519951 22519951) (.lf 27868371 27868371)) (.spT (.lf 22498383 22498383) (.lf 27851806 27851806))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_71 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10698181 10698181) (.lf 13356648 13356648)) (.spT (.lf 10680748 10680748) (.lf 13340482 13340482))) (.spC (.spT (.lf 16015116 16015116) (.lf 17226384 17459294)) (.spT (.lf 16000216 16000216) (.lf 17209586 17442496)))) (.spT (.spC (.spT (.lf 10663397 10663397) (.lf 13324396 13324396)) (.spT (.lf 10646127 10646127) (.lf 13308390 13308390))) (.spC (.spT (.lf 15985395 15985395) (.lf 17201138 17433969)) (.spT (.lf 15970652 15970652) (.lf 17184373 17417204))))) (.spC (.spT (.lf 22655408 22655408) (.lf 27973610 27973610)) (.spT (.lf 22632091 22632091) (.lf 27955353 27955353)))) (.spT (.spC (.spT (.spC (.spT (.lf 10628938 10628938) (.lf 13292463 13292463)) (.spT (.lf 10611829 10611829) (.lf 13276615 13276615))) (.spC (.spT (.lf 15955988 15955988) (.lf 17174053 17406920)) (.spT (.lf 15941402 15941402) (.lf 17148884 17381750)))) (.spT (.spC (.spT (.lf 10594799 10594799) (.lf 13260846 13260846)) (.spT (.lf 10577848 10577848) (.lf 13245154 13245154))) (.spC (.spT (.lf 15926893 15926893) (.lf 17140461 17373250)) (.spT (.lf 15912460 15912460) (.lf 17132087 17364876))))) (.spC (.spT (.lf 22609076 22609076) (.lf 27937389 27937389)) (.spT (.lf 22586359 22586359) (.lf 27919712 27919712))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10560976 10560976) (.lf 13229540 13229540)) (.spT (.lf 10544182 10544182) (.lf 13214002 13214002))) (.spC (.spT (.lf 15898104 15898104) (.lf 17116091 17348992)) (.spT (.lf 15883823 15883823) (.lf 17099376 17332277)))) (.spT (.spC (.spT (.lf 10527465 10527465) (.lf 13198541 13198541)) (.spT (.lf 10510825 10510825) (.lf 13183155 13183155))) (.spC (.spT (.lf 15869617 15869617) (.lf 17091084 17323907)) (.spT (.lf 15855486 15855486) (.lf 17074401 17307225))))) (.spC (.spT (.lf 22563935 22563935) (.lf 27902320 27902320)) (.spT (.lf 22541801 22541801) (.lf 27885207 27885207)))) (.spT (.spC (.spT (.spC (.spT (.lf 10494261 10494261) (.lf 13167845 13167845)) (.spT (.lf 10477773 10477773) (.lf 13152609 13152609))) (.spC (.spT (.lf 15841428 15841428) (.lf 17065926 17297585)) (.spT (.lf 15827444 15827444) (.lf 17049285 17280943)))) (.spT (.spC (.spT (.lf 10461360 10461360) (.lf 13137447 13137447)) (.spT (.lf 10445022 10445022) (.lf 13122358 13122358))) (.spC (.spT (.lf 15813533 15813533) (.lf 17032789 17264386)) (.spT (.lf 15799695 15799695) (.lf 17024484 17256081))))) (.spC (.spT (.lf 22519951 22519951) (.lf 27868371 27868371)) (.spT (.lf 22498383 22498383) (.lf 27851806 27851806)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩) (by decide +kernel) c4_B0b_sub_71_p0 c4_B0b_sub_71_p1) c4_B0b_sub_71_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩) (by decide +kernel) c4_B0b_sub_71_p3 c4_B0b_sub_71_p4) c4_B0b_sub_71_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩) (by decide +kernel) c4_B0b_sub_71_p6 c4_B0b_sub_71_p7) c4_B0b_sub_71_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩) (by decide +kernel) c4_B0b_sub_71_p9 c4_B0b_sub_71_p10) c4_B0b_sub_71_p11)))

private theorem c4_B0b_sub_72_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10428758 10428758) (.lf 13107343 13107343)) (.spT (.lf 10412568 10412568) (.lf 13092401 13092401))) (.spC (.spT (.lf 15785928 15785928) (.lf 17010964 17239559)) (.spT (.lf 15772233 15772233) (.lf 16994368 17222963)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_72_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10396452 10396452) (.lf 13077530 13077530)) (.spT (.lf 10380408 10380408) (.lf 13062731 13062731))) (.spC (.spT (.lf 15758609 15758609) (.lf 16980953 17209493)) (.spT (.lf 15745055 15745055) (.lf 16972657 17201197)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_72_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22477093 22477093) (.lf 27835510 27835510)) (.spT (.lf 22456076 22456076) (.lf 27819478 27819478))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_72_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10364436 10364436) (.lf 13048004 13048004)) (.spT (.lf 10348536 10348536) (.lf 13033347 13033347))) (.spC (.spT (.lf 15731571 15731571) (.lf 16952987 17185989)) (.spT (.lf 15718157 15718157) (.lf 16944717 17177719)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_72_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10332707 10332707) (.lf 13018760 13018760)) (.spT (.lf 10316950 10316950) (.lf 13004243 13004243))) (.spC (.spT (.lf 15704812 15704812) (.lf 16928226 17161151)) (.spT (.lf 15691536 15691536) (.lf 16919973 17152898)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_72_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22435329 22435329) (.lf 27803708 27803708)) (.spT (.lf 22414848 22414848) (.lf 27788194 27788194))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_72_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10301262 10301262) (.lf 12989795 12989795)) (.spT (.lf 10285645 10285645) (.lf 12975416 12975416))) (.spC (.spT (.lf 15678328 15678328) (.lf 16906467 17139503)) (.spT (.lf 15665187 15665187) (.lf 16889964 17123001)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_72_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10270097 10270097) (.lf 12961106 12961106)) (.spT (.lf 10254618 10254618) (.lf 12946863 12946863))) (.spC (.spT (.lf 15652114 15652114) (.lf 16881729 17114690)) (.spT (.lf 15639108 15639108) (.lf 16865259 17098220)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_72_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22394630 22394630) (.lf 27772934 27772934)) (.spT (.lf 22374670 22374670) (.lf 27757924 27757924))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_72_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10239207 10239207) (.lf 12932688 12932688)) (.spT (.lf 10223865 10223865) (.lf 12918579 12918579))) (.spC (.spT (.lf 15626168 15626168) (.lf 16857025 17083133)) (.spT (.lf 15613294 15613294) (.lf 16840587 17066695)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_72_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10208590 10208590) (.lf 12904538 12904538)) (.spT (.lf 10193382 10193382) (.lf 12890562 12890562))) (.spC (.spT (.lf 15600485 15600485) (.lf 16835323 17061328)) (.spT (.lf 15587741 15587741) (.lf 16818890 17044896)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_72_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22354966 22354966) (.lf 27743161 27743161)) (.spT (.lf 22335514 22335514) (.lf 27728641 27728641))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_72 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10428758 10428758) (.lf 13107343 13107343)) (.spT (.lf 10412568 10412568) (.lf 13092401 13092401))) (.spC (.spT (.lf 15785928 15785928) (.lf 17010964 17239559)) (.spT (.lf 15772233 15772233) (.lf 16994368 17222963)))) (.spT (.spC (.spT (.lf 10396452 10396452) (.lf 13077530 13077530)) (.spT (.lf 10380408 10380408) (.lf 13062731 13062731))) (.spC (.spT (.lf 15758609 15758609) (.lf 16980953 17209493)) (.spT (.lf 15745055 15745055) (.lf 16972657 17201197))))) (.spC (.spT (.lf 22477093 22477093) (.lf 27835510 27835510)) (.spT (.lf 22456076 22456076) (.lf 27819478 27819478)))) (.spT (.spC (.spT (.spC (.spT (.lf 10364436 10364436) (.lf 13048004 13048004)) (.spT (.lf 10348536 10348536) (.lf 13033347 13033347))) (.spC (.spT (.lf 15731571 15731571) (.lf 16952987 17185989)) (.spT (.lf 15718157 15718157) (.lf 16944717 17177719)))) (.spT (.spC (.spT (.lf 10332707 10332707) (.lf 13018760 13018760)) (.spT (.lf 10316950 10316950) (.lf 13004243 13004243))) (.spC (.spT (.lf 15704812 15704812) (.lf 16928226 17161151)) (.spT (.lf 15691536 15691536) (.lf 16919973 17152898))))) (.spC (.spT (.lf 22435329 22435329) (.lf 27803708 27803708)) (.spT (.lf 22414848 22414848) (.lf 27788194 27788194))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10301262 10301262) (.lf 12989795 12989795)) (.spT (.lf 10285645 10285645) (.lf 12975416 12975416))) (.spC (.spT (.lf 15678328 15678328) (.lf 16906467 17139503)) (.spT (.lf 15665187 15665187) (.lf 16889964 17123001)))) (.spT (.spC (.spT (.lf 10270097 10270097) (.lf 12961106 12961106)) (.spT (.lf 10254618 10254618) (.lf 12946863 12946863))) (.spC (.spT (.lf 15652114 15652114) (.lf 16881729 17114690)) (.spT (.lf 15639108 15639108) (.lf 16865259 17098220))))) (.spC (.spT (.lf 22394630 22394630) (.lf 27772934 27772934)) (.spT (.lf 22374670 22374670) (.lf 27757924 27757924)))) (.spT (.spC (.spT (.spC (.spT (.lf 10239207 10239207) (.lf 12932688 12932688)) (.spT (.lf 10223865 10223865) (.lf 12918579 12918579))) (.spC (.spT (.lf 15626168 15626168) (.lf 16857025 17083133)) (.spT (.lf 15613294 15613294) (.lf 16840587 17066695)))) (.spT (.spC (.spT (.lf 10208590 10208590) (.lf 12904538 12904538)) (.spT (.lf 10193382 10193382) (.lf 12890562 12890562))) (.spC (.spT (.lf 15600485 15600485) (.lf 16835323 17061328)) (.spT (.lf 15587741 15587741) (.lf 16818890 17044896))))) (.spC (.spT (.lf 22354966 22354966) (.lf 27743161 27743161)) (.spT (.lf 22335514 22335514) (.lf 27728641 27728641)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩) (by decide +kernel) c4_B0b_sub_72_p0 c4_B0b_sub_72_p1) c4_B0b_sub_72_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩) (by decide +kernel) c4_B0b_sub_72_p3 c4_B0b_sub_72_p4) c4_B0b_sub_72_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩) (by decide +kernel) c4_B0b_sub_72_p6 c4_B0b_sub_72_p7) c4_B0b_sub_72_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩) (by decide +kernel) c4_B0b_sub_72_p9 c4_B0b_sub_72_p10) c4_B0b_sub_72_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10988713 10988713) (.lf 13626752 13626752)) (.spT (.lf 10969890 10969890) (.lf 13609215 13609215))) (.spC (.spT (.lf 16264791 16264791) (.lf 17464055 17699306)) (.spT (.lf 16248540 16248540) (.lf 17447017 17682268)))) (.spT (.spC (.spT (.lf 10951159 10951159) (.lf 13591769 13591769)) (.spT (.lf 10932518 10932518) (.lf 13574412 13574412))) (.spC (.spT (.lf 16232379 16232379) (.lf 17438515 17673685)) (.spT (.lf 16216306 16216306) (.lf 17421510 17656680))))) (.spC (.spT (.lf 22853359 22853359) (.lf 28130723 28130723)) (.spT (.lf 22827462 22827462) (.lf 28109966 28109966)))) (.spT (.spC (.spT (.spC (.spT (.lf 10913968 10913968) (.lf 13557144 13557144)) (.spT (.lf 10895507 10895507) (.lf 13539965 13539965))) (.spC (.spT (.lf 16200320 16200320) (.lf 17404463 17637172)) (.spT (.lf 16184422 16184422) (.lf 17387500 17620208)))) (.spT (.spC (.spT (.lf 10877136 10877136) (.lf 13522873 13522873)) (.spT (.lf 10858852 10858852) (.lf 13505869 13505869))) (.spC (.spT (.lf 16168611 16168611) (.lf 17378935 17611564)) (.spT (.lf 16152885 16152885) (.lf 17362005 17594634))))) (.spC (.spT (.lf 22801903 22801903) (.lf 28089538 28089538)) (.spT (.lf 22776680 22776680) (.lf 28069434 28069434))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10840657 10840657) (.lf 13488951 13488951)) (.spT (.lf 10822549 10822549) (.lf 13472119 13472119))) (.spC (.spT (.lf 16137244 16137244) (.lf 17343346 17576077)) (.spT (.lf 16121688 16121688) (.lf 17326401 17559131)))) (.spT (.spC (.spT (.lf 10804527 10804527) (.lf 13455372 13455372)) (.spT (.lf 10786592 10786592) (.lf 13438710 13438710))) (.spC (.spT (.lf 16106216 16106216) (.lf 17317845 17550477)) (.spT (.lf 16090828 16090828) (.lf 17300942 17533573))))) (.spC (.spT (.lf 22751785 22751785) (.lf 28049649 28049649)) (.spT (.lf 22727216 22727216) (.lf 28030179 28030179)))) (.spT (.spC (.spT (.spC (.spT (.lf 10768741 10768741) (.lf 13422132 13422132)) (.spT (.lf 10750975 10750975) (.lf 13405637 13405637))) (.spC (.spT (.lf 16075522 16075522) (.lf 17285326 17518072)) (.spT (.lf 16060299 16060299) (.lf 17268454 17501200)))) (.spT (.spC (.spT (.lf 10733294 10733294) (.lf 13389225 13389225)) (.spT (.lf 10715696 10715696) (.lf 13372896 13372896))) (.spC (.spT (.lf 16045157 16045157) (.lf 17260039 17492686)) (.spT (.lf 16030096 16030096) (.lf 17243208 17475855))))) (.spC (.spT (.lf 22702966 22702966) (.lf 28011019 28011019)) (.spT (.lf 22679032 22679032) (.lf 27992164 27992164)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10698181 10698181) (.lf 13356648 13356648)) (.spT (.lf 10680748 10680748) (.lf 13340482 13340482))) (.spC (.spT (.lf 16015116 16015116) (.lf 17226384 17459294)) (.spT (.lf 16000216 16000216) (.lf 17209586 17442496)))) (.spT (.spC (.spT (.lf 10663397 10663397) (.lf 13324396 13324396)) (.spT (.lf 10646127 10646127) (.lf 13308390 13308390))) (.spC (.spT (.lf 15985395 15985395) (.lf 17201138 17433969)) (.spT (.lf 15970652 15970652) (.lf 17184373 17417204))))) (.spC (.spT (.lf 22655408 22655408) (.lf 27973610 27973610)) (.spT (.lf 22632091 22632091) (.lf 27955353 27955353)))) (.spT (.spC (.spT (.spC (.spT (.lf 10628938 10628938) (.lf 13292463 13292463)) (.spT (.lf 10611829 10611829) (.lf 13276615 13276615))) (.spC (.spT (.lf 15955988 15955988) (.lf 17174053 17406920)) (.spT (.lf 15941402 15941402) (.lf 17148884 17381750)))) (.spT (.spC (.spT (.lf 10594799 10594799) (.lf 13260846 13260846)) (.spT (.lf 10577848 10577848) (.lf 13245154 13245154))) (.spC (.spT (.lf 15926893 15926893) (.lf 17140461 17373250)) (.spT (.lf 15912460 15912460) (.lf 17132087 17364876))))) (.spC (.spT (.lf 22609076 22609076) (.lf 27937389 27937389)) (.spT (.lf 22586359 22586359) (.lf 27919712 27919712))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10560976 10560976) (.lf 13229540 13229540)) (.spT (.lf 10544182 10544182) (.lf 13214002 13214002))) (.spC (.spT (.lf 15898104 15898104) (.lf 17116091 17348992)) (.spT (.lf 15883823 15883823) (.lf 17099376 17332277)))) (.spT (.spC (.spT (.lf 10527465 10527465) (.lf 13198541 13198541)) (.spT (.lf 10510825 10510825) (.lf 13183155 13183155))) (.spC (.spT (.lf 15869617 15869617) (.lf 17091084 17323907)) (.spT (.lf 15855486 15855486) (.lf 17074401 17307225))))) (.spC (.spT (.lf 22563935 22563935) (.lf 27902320 27902320)) (.spT (.lf 22541801 22541801) (.lf 27885207 27885207)))) (.spT (.spC (.spT (.spC (.spT (.lf 10494261 10494261) (.lf 13167845 13167845)) (.spT (.lf 10477773 10477773) (.lf 13152609 13152609))) (.spC (.spT (.lf 15841428 15841428) (.lf 17065926 17297585)) (.spT (.lf 15827444 15827444) (.lf 17049285 17280943)))) (.spT (.spC (.spT (.lf 10461360 10461360) (.lf 13137447 13137447)) (.spT (.lf 10445022 10445022) (.lf 13122358 13122358))) (.spC (.spT (.lf 15813533 15813533) (.lf 17032789 17264386)) (.spT (.lf 15799695 15799695) (.lf 17024484 17256081))))) (.spC (.spT (.lf 22519951 22519951) (.lf 27868371 27868371)) (.spT (.lf 22498383 22498383) (.lf 27851806 27851806)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10428758 10428758) (.lf 13107343 13107343)) (.spT (.lf 10412568 10412568) (.lf 13092401 13092401))) (.spC (.spT (.lf 15785928 15785928) (.lf 17010964 17239559)) (.spT (.lf 15772233 15772233) (.lf 16994368 17222963)))) (.spT (.spC (.spT (.lf 10396452 10396452) (.lf 13077530 13077530)) (.spT (.lf 10380408 10380408) (.lf 13062731 13062731))) (.spC (.spT (.lf 15758609 15758609) (.lf 16980953 17209493)) (.spT (.lf 15745055 15745055) (.lf 16972657 17201197))))) (.spC (.spT (.lf 22477093 22477093) (.lf 27835510 27835510)) (.spT (.lf 22456076 22456076) (.lf 27819478 27819478)))) (.spT (.spC (.spT (.spC (.spT (.lf 10364436 10364436) (.lf 13048004 13048004)) (.spT (.lf 10348536 10348536) (.lf 13033347 13033347))) (.spC (.spT (.lf 15731571 15731571) (.lf 16952987 17185989)) (.spT (.lf 15718157 15718157) (.lf 16944717 17177719)))) (.spT (.spC (.spT (.lf 10332707 10332707) (.lf 13018760 13018760)) (.spT (.lf 10316950 10316950) (.lf 13004243 13004243))) (.spC (.spT (.lf 15704812 15704812) (.lf 16928226 17161151)) (.spT (.lf 15691536 15691536) (.lf 16919973 17152898))))) (.spC (.spT (.lf 22435329 22435329) (.lf 27803708 27803708)) (.spT (.lf 22414848 22414848) (.lf 27788194 27788194))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10301262 10301262) (.lf 12989795 12989795)) (.spT (.lf 10285645 10285645) (.lf 12975416 12975416))) (.spC (.spT (.lf 15678328 15678328) (.lf 16906467 17139503)) (.spT (.lf 15665187 15665187) (.lf 16889964 17123001)))) (.spT (.spC (.spT (.lf 10270097 10270097) (.lf 12961106 12961106)) (.spT (.lf 10254618 10254618) (.lf 12946863 12946863))) (.spC (.spT (.lf 15652114 15652114) (.lf 16881729 17114690)) (.spT (.lf 15639108 15639108) (.lf 16865259 17098220))))) (.spC (.spT (.lf 22394630 22394630) (.lf 27772934 27772934)) (.spT (.lf 22374670 22374670) (.lf 27757924 27757924)))) (.spT (.spC (.spT (.spC (.spT (.lf 10239207 10239207) (.lf 12932688 12932688)) (.spT (.lf 10223865 10223865) (.lf 12918579 12918579))) (.spC (.spT (.lf 15626168 15626168) (.lf 16857025 17083133)) (.spT (.lf 15613294 15613294) (.lf 16840587 17066695)))) (.spT (.spC (.spT (.lf 10208590 10208590) (.lf 12904538 12904538)) (.spT (.lf 10193382 10193382) (.lf 12890562 12890562))) (.spC (.spT (.lf 15600485 15600485) (.lf 16835323 17061328)) (.spT (.lf 15587741 15587741) (.lf 16818890 17044896))))) (.spC (.spT (.lf 22354966 22354966) (.lf 27743161 27743161)) (.spT (.lf 22335514 22335514) (.lf 27728641 27728641)))))) = true) :=
  ⟨c4_B0b_sub_70, c4_B0b_sub_71, c4_B0b_sub_72⟩
