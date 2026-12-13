-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:56.318861+00:00
-- url     : https://prove2.me/submissions/0c4d9676-282a-4d9e-8365-5f236c205164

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

private theorem c4_B2a_sub_49_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 12979924 14525636) (.lf 12979924 14525636)) (.lf 19172981 19172981)) (.spT (.spC (.spT (.lf 12441663 12441663) (.lf 12979924 14516245)) (.spT (.lf 12416824 12416824) (.lf 12954647 14490968))) (.lf 19130072 19130072))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_49_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24528023 24528023) (.lf 25576972 28681823)) (.spT (.lf 24490748 24490748) (.lf 25564477 28656833))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_49_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12392121 12392121) (.lf 12935670 14462417)) (.spT (.lf 12367553 12367553) (.lf 12910455 14437201))) (.lf 19087692 19087692)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_49_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12343119 12343119) (.lf 12885239 14405710)) (.spT (.lf 12318818 12318818) (.lf 12860097 14380568))) (.lf 19045833 19045833)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_49_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24453989 24453989) (.lf 25514626 28609767)) (.spT (.lf 24417738 24417738) (.lf 25489721 28572410))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_49_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12294649 12294649) (.lf 12841277 14358425)) (.spT (.lf 12270610 12270610) (.lf 12828737 14339614))) (.lf 19004487 19004487)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_49_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12246701 12246701) (.lf 12803619 14307897)) (.spT (.lf 12222921 12222921) (.lf 12778612 14282890))) (.lf 18963646 18963646)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_49_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24381987 24381987) (.lf 25467382 28540349)) (.spT (.lf 24346726 24346726) (.lf 25430094 28490632))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_49_p8 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12199268 12199268) (.lf 12764296 14261363)) (.spT (.lf 12175741 12175741) (.lf 12739342 14236408))) (.lf 18923300 18923300)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_49_p9 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12152340 12152340) (.lf 12720680 14212430)) (.spT (.lf 12129064 12129064) (.lf 12695799 14187549))) (.lf 18883442 18883442)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_49_p10 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24311949 24311949) (.lf 25407775 28466141)) (.spT (.lf 24277647 24277647) (.lf 25382963 28428923))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_49 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 12979924 14525636) (.lf 12979924 14525636)) (.lf 19172981 19172981)) (.spT (.spC (.spT (.lf 12441663 12441663) (.lf 12979924 14516245)) (.spT (.lf 12416824 12416824) (.lf 12954647 14490968))) (.lf 19130072 19130072))) (.spC (.spT (.lf 24528023 24528023) (.lf 25576972 28681823)) (.spT (.lf 24490748 24490748) (.lf 25564477 28656833)))) (.spT (.spC (.spT (.spC (.spT (.lf 12392121 12392121) (.lf 12935670 14462417)) (.spT (.lf 12367553 12367553) (.lf 12910455 14437201))) (.lf 19087692 19087692)) (.spT (.spC (.spT (.lf 12343119 12343119) (.lf 12885239 14405710)) (.spT (.lf 12318818 12318818) (.lf 12860097 14380568))) (.lf 19045833 19045833))) (.spC (.spT (.lf 24453989 24453989) (.lf 25514626 28609767)) (.spT (.lf 24417738 24417738) (.lf 25489721 28572410))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12294649 12294649) (.lf 12841277 14358425)) (.spT (.lf 12270610 12270610) (.lf 12828737 14339614))) (.lf 19004487 19004487)) (.spT (.spC (.spT (.lf 12246701 12246701) (.lf 12803619 14307897)) (.spT (.lf 12222921 12222921) (.lf 12778612 14282890))) (.lf 18963646 18963646))) (.spC (.spT (.lf 24381987 24381987) (.lf 25467382 28540349)) (.spT (.lf 24346726 24346726) (.lf 25430094 28490632)))) (.spT (.spC (.spT (.spC (.spT (.lf 12199268 12199268) (.lf 12764296 14261363)) (.spT (.lf 12175741 12175741) (.lf 12739342 14236408))) (.lf 18923300 18923300)) (.spT (.spC (.spT (.lf 12152340 12152340) (.lf 12720680 14212430)) (.spT (.lf 12129064 12129064) (.lf 12695799 14187549))) (.lf 18883442 18883442))) (.spC (.spT (.lf 24311949 24311949) (.lf 25407775 28466141)) (.spT (.lf 24277647 24277647) (.lf 25382963 28428923)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_49_p0 c4_B2a_sub_49_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩) (by decide +kernel) c4_B2a_sub_49_p2 c4_B2a_sub_49_p3) c4_B2a_sub_49_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩) (by decide +kernel) c4_B2a_sub_49_p5 c4_B2a_sub_49_p6) c4_B2a_sub_49_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩) (by decide +kernel) c4_B2a_sub_49_p8 c4_B2a_sub_49_p9) c4_B2a_sub_49_p10)))

private theorem c4_B2a_sub_50_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12105911 12105911) (.lf 12675425 14158712)) (.spT (.lf 12082880 12082880) (.lf 12650596 14133882))) (.lf 18844065 18844065)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_50_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12059971 12059971) (.lf 12638318 14114934)) (.spT (.lf 12037183 12037183) (.lf 12607356 14083972))) (.lf 18805160 18805160)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_50_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24243812 24243812) (.lf 25346132 28394842)) (.spT (.lf 24210437 24210437) (.lf 25321405 28357750))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_50_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12014514 12014514) (.lf 12599229 14064508)) (.spT (.lf 11991964 11991964) (.lf 12574525 14045980))) (.lf 18766719 18766719)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_50_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11969532 11969532) (.lf 12552685 14015063)) (.spT (.lf 11947217 11947217) (.lf 12528168 13990546))) (.lf 18728737 18728737)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_50_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24177515 24177515) (.lf 25299113 28316634)) (.spT (.lf 24145038 24145038) (.lf 25274407 28291928))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_50_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11925017 11925017) (.lf 12513871 13969118)) (.spT (.lf 11902933 11902933) (.lf 12489406 13944653))) (.lf 18691204 18691204)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_50_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11880963 11880963) (.lf 12477278 13928283)) (.spT (.lf 11859106 11859106) (.lf 12452873 13903878))) (.lf 18654115 18654115)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_50_p8 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24112999 24112999) (.lf 25252282 28257809)) (.spT (.lf 24081391 24081391) (.lf 25227621 28233148))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_50_p9 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11837362 11837362) (.lf 12436876 13877732)) (.spT (.lf 11815729 11815729) (.lf 12418693 13859550))) (.lf 18617463 18617463)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_50_p10 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11794206 11794206) (.lf 12406527 13840808)) (.spT (.lf 11772794 11772794) (.lf 12382343 13810577))) (.lf 18581240 18581240)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_50_p11 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24050208 24050208) (.lf 25202961 28186998)) (.spT (.lf 24019442 24019442) (.lf 25178373 28162410))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_50 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12105911 12105911) (.lf 12675425 14158712)) (.spT (.lf 12082880 12082880) (.lf 12650596 14133882))) (.lf 18844065 18844065)) (.spT (.spC (.spT (.lf 12059971 12059971) (.lf 12638318 14114934)) (.spT (.lf 12037183 12037183) (.lf 12607356 14083972))) (.lf 18805160 18805160))) (.spC (.spT (.lf 24243812 24243812) (.lf 25346132 28394842)) (.spT (.lf 24210437 24210437) (.lf 25321405 28357750)))) (.spT (.spC (.spT (.spC (.spT (.lf 12014514 12014514) (.lf 12599229 14064508)) (.spT (.lf 11991964 11991964) (.lf 12574525 14045980))) (.lf 18766719 18766719)) (.spT (.spC (.spT (.lf 11969532 11969532) (.lf 12552685 14015063)) (.spT (.lf 11947217 11947217) (.lf 12528168 13990546))) (.lf 18728737 18728737))) (.spC (.spT (.lf 24177515 24177515) (.lf 25299113 28316634)) (.spT (.lf 24145038 24145038) (.lf 25274407 28291928))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11925017 11925017) (.lf 12513871 13969118)) (.spT (.lf 11902933 11902933) (.lf 12489406 13944653))) (.lf 18691204 18691204)) (.spT (.spC (.spT (.lf 11880963 11880963) (.lf 12477278 13928283)) (.spT (.lf 11859106 11859106) (.lf 12452873 13903878))) (.lf 18654115 18654115))) (.spC (.spT (.lf 24112999 24112999) (.lf 25252282 28257809)) (.spT (.lf 24081391 24081391) (.lf 25227621 28233148)))) (.spT (.spC (.spT (.spC (.spT (.lf 11837362 11837362) (.lf 12436876 13877732)) (.spT (.lf 11815729 11815729) (.lf 12418693 13859550))) (.lf 18617463 18617463)) (.spT (.spC (.spT (.lf 11794206 11794206) (.lf 12406527 13840808)) (.spT (.lf 11772794 11772794) (.lf 12382343 13810577))) (.lf 18581240 18581240))) (.spC (.spT (.lf 24050208 24050208) (.lf 25202961 28186998)) (.spT (.lf 24019442 24019442) (.lf 25178373 28162410)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩) (by decide +kernel) c4_B2a_sub_50_p0 c4_B2a_sub_50_p1) c4_B2a_sub_50_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩) (by decide +kernel) c4_B2a_sub_50_p3 c4_B2a_sub_50_p4) c4_B2a_sub_50_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩) (by decide +kernel) c4_B2a_sub_50_p6 c4_B2a_sub_50_p7) c4_B2a_sub_50_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩) (by decide +kernel) c4_B2a_sub_50_p9 c4_B2a_sub_50_p10) c4_B2a_sub_50_p11)))

private theorem c4_B2a_sub_51_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11751491 11751491) (.lf 12367400 13791509)) (.spT (.lf 11730295 11730295) (.lf 12343269 13767377))) (.lf 18545440 18545440)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_51_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11709208 11709208) (.lf 12325117 13744095)) (.spT (.lf 11688226 11688226) (.lf 12307071 13720034))) (.lf 18510056 18510056)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_51_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23989087 23989087) (.lf 25152497 28121766)) (.spT (.lf 23959138 23959138) (.lf 25127910 28097179))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_51_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11667351 11667351) (.lf 12290612 13703537)) (.spT (.lf 11646580 11646580) (.lf 12266606 13679532))) (.lf 18475083 18475083)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_51_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11625914 11625914) (.lf 12244560 13653629)) (.spT (.lf 11605351 11605351) (.lf 12232637 13635745))) (.lf 18440513 18440513)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_51_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23929587 23929587) (.lf 25103395 28061069)) (.spT (.lf 23900428 23900428) (.lf 25078880 28036554))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_51_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11584890 11584890) (.lf 12214718 13616524)) (.spT (.lf 11564532 11564532) (.lf 12196878 13592737))) (.lf 18406342 18406342)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_51_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11544274 11544274) (.lf 12179002 13574183)) (.spT (.lf 11524117 11524117) (.lf 12161197 13550442))) (.lf 18372562 18372562)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_51_p8 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23871656 23871656) (.lf 25054437 28000465)) (.spT (.lf 23843265 23843265) (.lf 25042215 27976022))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_51_p9 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11504060 11504060) (.lf 12143391 13534395)) (.spT (.lf 11484101 11484101) (.lf 12119697 13510700))) (.lf 18339168 18339168)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_51_p10 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11464241 11464241) (.lf 12107806 13487709)) (.spT (.lf 11444477 11444477) (.lf 12090079 13464072))) (.lf 18306155 18306155)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_51_p11 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23815248 23815248) (.lf 25017712 27942809)) (.spT (.lf 23787601 23787601) (.lf 24993328 27918426))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_51 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11751491 11751491) (.lf 12367400 13791509)) (.spT (.lf 11730295 11730295) (.lf 12343269 13767377))) (.lf 18545440 18545440)) (.spT (.spC (.spT (.lf 11709208 11709208) (.lf 12325117 13744095)) (.spT (.lf 11688226 11688226) (.lf 12307071 13720034))) (.lf 18510056 18510056))) (.spC (.spT (.lf 23989087 23989087) (.lf 25152497 28121766)) (.spT (.lf 23959138 23959138) (.lf 25127910 28097179)))) (.spT (.spC (.spT (.spC (.spT (.lf 11667351 11667351) (.lf 12290612 13703537)) (.spT (.lf 11646580 11646580) (.lf 12266606 13679532))) (.lf 18475083 18475083)) (.spT (.spC (.spT (.lf 11625914 11625914) (.lf 12244560 13653629)) (.spT (.lf 11605351 11605351) (.lf 12232637 13635745))) (.lf 18440513 18440513))) (.spC (.spT (.lf 23929587 23929587) (.lf 25103395 28061069)) (.spT (.lf 23900428 23900428) (.lf 25078880 28036554))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11584890 11584890) (.lf 12214718 13616524)) (.spT (.lf 11564532 11564532) (.lf 12196878 13592737))) (.lf 18406342 18406342)) (.spT (.spC (.spT (.lf 11544274 11544274) (.lf 12179002 13574183)) (.spT (.lf 11524117 11524117) (.lf 12161197 13550442))) (.lf 18372562 18372562))) (.spC (.spT (.lf 23871656 23871656) (.lf 25054437 28000465)) (.spT (.lf 23843265 23843265) (.lf 25042215 27976022)))) (.spT (.spC (.spT (.spC (.spT (.lf 11504060 11504060) (.lf 12143391 13534395)) (.spT (.lf 11484101 11484101) (.lf 12119697 13510700))) (.lf 18339168 18339168)) (.spT (.spC (.spT (.lf 11464241 11464241) (.lf 12107806 13487709)) (.spT (.lf 11444477 11444477) (.lf 12090079 13464072))) (.lf 18306155 18306155))) (.spC (.spT (.lf 23815248 23815248) (.lf 25017712 27942809)) (.spT (.lf 23787601 23787601) (.lf 24993328 27918426)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩) (by decide +kernel) c4_B2a_sub_51_p0 c4_B2a_sub_51_p1) c4_B2a_sub_51_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩) (by decide +kernel) c4_B2a_sub_51_p3 c4_B2a_sub_51_p4) c4_B2a_sub_51_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩) (by decide +kernel) c4_B2a_sub_51_p6 c4_B2a_sub_51_p7) c4_B2a_sub_51_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩) (by decide +kernel) c4_B2a_sub_51_p9 c4_B2a_sub_51_p10) c4_B2a_sub_51_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 12979924 14525636) (.lf 12979924 14525636)) (.lf 19172981 19172981)) (.spT (.spC (.spT (.lf 12441663 12441663) (.lf 12979924 14516245)) (.spT (.lf 12416824 12416824) (.lf 12954647 14490968))) (.lf 19130072 19130072))) (.spC (.spT (.lf 24528023 24528023) (.lf 25576972 28681823)) (.spT (.lf 24490748 24490748) (.lf 25564477 28656833)))) (.spT (.spC (.spT (.spC (.spT (.lf 12392121 12392121) (.lf 12935670 14462417)) (.spT (.lf 12367553 12367553) (.lf 12910455 14437201))) (.lf 19087692 19087692)) (.spT (.spC (.spT (.lf 12343119 12343119) (.lf 12885239 14405710)) (.spT (.lf 12318818 12318818) (.lf 12860097 14380568))) (.lf 19045833 19045833))) (.spC (.spT (.lf 24453989 24453989) (.lf 25514626 28609767)) (.spT (.lf 24417738 24417738) (.lf 25489721 28572410))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12294649 12294649) (.lf 12841277 14358425)) (.spT (.lf 12270610 12270610) (.lf 12828737 14339614))) (.lf 19004487 19004487)) (.spT (.spC (.spT (.lf 12246701 12246701) (.lf 12803619 14307897)) (.spT (.lf 12222921 12222921) (.lf 12778612 14282890))) (.lf 18963646 18963646))) (.spC (.spT (.lf 24381987 24381987) (.lf 25467382 28540349)) (.spT (.lf 24346726 24346726) (.lf 25430094 28490632)))) (.spT (.spC (.spT (.spC (.spT (.lf 12199268 12199268) (.lf 12764296 14261363)) (.spT (.lf 12175741 12175741) (.lf 12739342 14236408))) (.lf 18923300 18923300)) (.spT (.spC (.spT (.lf 12152340 12152340) (.lf 12720680 14212430)) (.spT (.lf 12129064 12129064) (.lf 12695799 14187549))) (.lf 18883442 18883442))) (.spC (.spT (.lf 24311949 24311949) (.lf 25407775 28466141)) (.spT (.lf 24277647 24277647) (.lf 25382963 28428923)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12105911 12105911) (.lf 12675425 14158712)) (.spT (.lf 12082880 12082880) (.lf 12650596 14133882))) (.lf 18844065 18844065)) (.spT (.spC (.spT (.lf 12059971 12059971) (.lf 12638318 14114934)) (.spT (.lf 12037183 12037183) (.lf 12607356 14083972))) (.lf 18805160 18805160))) (.spC (.spT (.lf 24243812 24243812) (.lf 25346132 28394842)) (.spT (.lf 24210437 24210437) (.lf 25321405 28357750)))) (.spT (.spC (.spT (.spC (.spT (.lf 12014514 12014514) (.lf 12599229 14064508)) (.spT (.lf 11991964 11991964) (.lf 12574525 14045980))) (.lf 18766719 18766719)) (.spT (.spC (.spT (.lf 11969532 11969532) (.lf 12552685 14015063)) (.spT (.lf 11947217 11947217) (.lf 12528168 13990546))) (.lf 18728737 18728737))) (.spC (.spT (.lf 24177515 24177515) (.lf 25299113 28316634)) (.spT (.lf 24145038 24145038) (.lf 25274407 28291928))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11925017 11925017) (.lf 12513871 13969118)) (.spT (.lf 11902933 11902933) (.lf 12489406 13944653))) (.lf 18691204 18691204)) (.spT (.spC (.spT (.lf 11880963 11880963) (.lf 12477278 13928283)) (.spT (.lf 11859106 11859106) (.lf 12452873 13903878))) (.lf 18654115 18654115))) (.spC (.spT (.lf 24112999 24112999) (.lf 25252282 28257809)) (.spT (.lf 24081391 24081391) (.lf 25227621 28233148)))) (.spT (.spC (.spT (.spC (.spT (.lf 11837362 11837362) (.lf 12436876 13877732)) (.spT (.lf 11815729 11815729) (.lf 12418693 13859550))) (.lf 18617463 18617463)) (.spT (.spC (.spT (.lf 11794206 11794206) (.lf 12406527 13840808)) (.spT (.lf 11772794 11772794) (.lf 12382343 13810577))) (.lf 18581240 18581240))) (.spC (.spT (.lf 24050208 24050208) (.lf 25202961 28186998)) (.spT (.lf 24019442 24019442) (.lf 25178373 28162410)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11751491 11751491) (.lf 12367400 13791509)) (.spT (.lf 11730295 11730295) (.lf 12343269 13767377))) (.lf 18545440 18545440)) (.spT (.spC (.spT (.lf 11709208 11709208) (.lf 12325117 13744095)) (.spT (.lf 11688226 11688226) (.lf 12307071 13720034))) (.lf 18510056 18510056))) (.spC (.spT (.lf 23989087 23989087) (.lf 25152497 28121766)) (.spT (.lf 23959138 23959138) (.lf 25127910 28097179)))) (.spT (.spC (.spT (.spC (.spT (.lf 11667351 11667351) (.lf 12290612 13703537)) (.spT (.lf 11646580 11646580) (.lf 12266606 13679532))) (.lf 18475083 18475083)) (.spT (.spC (.spT (.lf 11625914 11625914) (.lf 12244560 13653629)) (.spT (.lf 11605351 11605351) (.lf 12232637 13635745))) (.lf 18440513 18440513))) (.spC (.spT (.lf 23929587 23929587) (.lf 25103395 28061069)) (.spT (.lf 23900428 23900428) (.lf 25078880 28036554))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11584890 11584890) (.lf 12214718 13616524)) (.spT (.lf 11564532 11564532) (.lf 12196878 13592737))) (.lf 18406342 18406342)) (.spT (.spC (.spT (.lf 11544274 11544274) (.lf 12179002 13574183)) (.spT (.lf 11524117 11524117) (.lf 12161197 13550442))) (.lf 18372562 18372562))) (.spC (.spT (.lf 23871656 23871656) (.lf 25054437 28000465)) (.spT (.lf 23843265 23843265) (.lf 25042215 27976022)))) (.spT (.spC (.spT (.spC (.spT (.lf 11504060 11504060) (.lf 12143391 13534395)) (.spT (.lf 11484101 11484101) (.lf 12119697 13510700))) (.lf 18339168 18339168)) (.spT (.spC (.spT (.lf 11464241 11464241) (.lf 12107806 13487709)) (.spT (.lf 11444477 11444477) (.lf 12090079 13464072))) (.lf 18306155 18306155))) (.spC (.spT (.lf 23815248 23815248) (.lf 25017712 27942809)) (.spT (.lf 23787601 23787601) (.lf 24993328 27918426)))))) = true) :=
  ⟨c4_B2a_sub_49, c4_B2a_sub_50, c4_B2a_sub_51⟩
