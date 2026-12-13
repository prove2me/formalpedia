-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P03_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:35:11.689691+00:00
-- url     : https://prove2.me/submissions/eb82358d-038d-43e0-b82c-2f70b34d6c00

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

private theorem c4_B2a_sub_74_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11971455 11971455) (.lf 12449731 13965274)) (.spT (.lf 11950454 11950454) (.lf 12425391 13940934))) (.lf 18559217 18559217)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_74_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11929560 11929560) (.lf 12413328 13927390)) (.spT (.lf 11908772 11908772) (.lf 12389060 13903122))) (.lf 18512694 18512694)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_74_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23837838 23837838) (.lf 24783156 27853916)) (.spT (.lf 23787527 23787527) (.lf 24734799 27793469))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_74_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11888088 11888088) (.lf 12370976 13871797)) (.spT (.lf 11867508 11867508) (.lf 12358872 13853640))) (.lf 18466683 18466683)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_74_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11847031 11847031) (.lf 12328743 13827938)) (.spT (.lf 11826656 11826656) (.lf 12316668 13809825))) (.lf 18421176 18421176)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_74_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23737801 23737801) (.lf 24681796 27732501)) (.spT (.lf 23688653 23688653) (.lf 24645676 27684341))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_74_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11806383 11806383) (.lf 12292623 13786023)) (.spT (.lf 11786211 11786211) (.lf 12280583 13761943))) (.lf 18376167 18376167)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_74_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11766139 11766139) (.lf 12262629 13742221)) (.spT (.lf 11746166 11746166) (.lf 12232588 13712180))) (.lf 18331647 18331647)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_74_p8 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23640073 23640073) (.lf 24599874 27618615)) (.spT (.lf 23592053 23592053) (.lf 24551874 27558615))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_74_p9 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11726292 11726292) (.lf 12224717 13695312)) (.spT (.lf 11706515 11706515) (.lf 12206749 13677343))) (.lf 18287610 18287610)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_74_p10 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11686836 11686836) (.lf 12188955 13651973)) (.spT (.lf 11667254 11667254) (.lf 12165055 13634048))) (.lf 18244049 18244049)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_74_p11 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23544585 23544585) (.lf 24511157 27511051)) (.spT (.lf 23497662 23497662) (.lf 24463284 27451210))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_74 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11971455 11971455) (.lf 12449731 13965274)) (.spT (.lf 11950454 11950454) (.lf 12425391 13940934))) (.lf 18559217 18559217)) (.spT (.spC (.spT (.lf 11929560 11929560) (.lf 12413328 13927390)) (.spT (.lf 11908772 11908772) (.lf 12389060 13903122))) (.lf 18512694 18512694))) (.spC (.spT (.lf 23837838 23837838) (.lf 24783156 27853916)) (.spT (.lf 23787527 23787527) (.lf 24734799 27793469)))) (.spT (.spC (.spT (.spC (.spT (.lf 11888088 11888088) (.lf 12370976 13871797)) (.spT (.lf 11867508 11867508) (.lf 12358872 13853640))) (.lf 18466683 18466683)) (.spT (.spC (.spT (.lf 11847031 11847031) (.lf 12328743 13827938)) (.spT (.lf 11826656 11826656) (.lf 12316668 13809825))) (.lf 18421176 18421176))) (.spC (.spT (.lf 23737801 23737801) (.lf 24681796 27732501)) (.spT (.lf 23688653 23688653) (.lf 24645676 27684341))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11806383 11806383) (.lf 12292623 13786023)) (.spT (.lf 11786211 11786211) (.lf 12280583 13761943))) (.lf 18376167 18376167)) (.spT (.spC (.spT (.lf 11766139 11766139) (.lf 12262629 13742221)) (.spT (.lf 11746166 11746166) (.lf 12232588 13712180))) (.lf 18331647 18331647))) (.spC (.spT (.lf 23640073 23640073) (.lf 24599874 27618615)) (.spT (.lf 23592053 23592053) (.lf 24551874 27558615)))) (.spT (.spC (.spT (.spC (.spT (.lf 11726292 11726292) (.lf 12224717 13695312)) (.spT (.lf 11706515 11706515) (.lf 12206749 13677343))) (.lf 18287610 18287610)) (.spT (.spC (.spT (.lf 11686836 11686836) (.lf 12188955 13651973)) (.spT (.lf 11667254 11667254) (.lf 12165055 13634048))) (.lf 18244049 18244049))) (.spC (.spT (.lf 23544585 23544585) (.lf 24511157 27511051)) (.spT (.lf 23497662 23497662) (.lf 24463284 27451210)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩) (by decide +kernel) c4_B2a_sub_74_p0 c4_B2a_sub_74_p1) c4_B2a_sub_74_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩) (by decide +kernel) c4_B2a_sub_74_p3 c4_B2a_sub_74_p4) c4_B2a_sub_74_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩) (by decide +kernel) c4_B2a_sub_74_p6 c4_B2a_sub_74_p7) c4_B2a_sub_74_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩) (by decide +kernel) c4_B2a_sub_74_p9 c4_B2a_sub_74_p10) c4_B2a_sub_74_p11)))

private theorem c4_B2a_sub_75_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11647767 11647767) (.lf 12157118 13608030)) (.spT (.lf 11628375 11628375) (.lf 12133281 13596112))) (.lf 18200956 18200956)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_75_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11609078 11609078) (.lf 12112288 13564908)) (.spT (.lf 11589875 11589875) (.lf 12100448 13547148))) (.lf 18158326 18158326)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_75_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23451274 23451274) (.lf 24427670 27403304)) (.spT (.lf 23405414 23405414) (.lf 24380006 27343725))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_75_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11570764 11570764) (.lf 12082728 13523023)) (.spT (.lf 11551746 11551746) (.lf 12065021 13505315))) (.lf 18116151 18116151)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_75_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11532820 11532820) (.lf 12047427 13481368)) (.spT (.lf 11513985 11513985) (.lf 12023874 13457815))) (.lf 18074424 18074424)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_75_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23360076 23360076) (.lf 24346619 27293770)) (.spT (.lf 23315251 23315251) (.lf 24310955 27246218))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_75_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11495241 11495241) (.lf 12006258 13433604)) (.spT (.lf 11476586 11476586) (.lf 11994510 13415982))) (.lf 18033141 18033141)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_75_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11458020 11458020) (.lf 11977003 13398014)) (.spT (.lf 11439543 11439543) (.lf 11959424 13374576))) (.lf 17992293 17992293)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_75_p8 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23270932 23270932) (.lf 24263496 27189271)) (.spT (.lf 23227112 23227112) (.lf 24227971 27141905))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_75_p9 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11421154 11421154) (.lf 11947748 13354105)) (.spT (.lf 11402853 11402853) (.lf 11930212 13336570))) (.lf 17951876 17951876)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_75_p10 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11384638 11384638) (.lf 11909098 13311445)) (.spT (.lf 11366509 11366509) (.lf 11891678 13294026))) (.lf 17911884 17911884)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_75_p11 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23183783 23183783) (.lf 24180604 27096901)) (.spT (.lf 23140940 23140940) (.lf 24145218 27037924))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_75 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11647767 11647767) (.lf 12157118 13608030)) (.spT (.lf 11628375 11628375) (.lf 12133281 13596112))) (.lf 18200956 18200956)) (.spT (.spC (.spT (.lf 11609078 11609078) (.lf 12112288 13564908)) (.spT (.lf 11589875 11589875) (.lf 12100448 13547148))) (.lf 18158326 18158326))) (.spC (.spT (.lf 23451274 23451274) (.lf 24427670 27403304)) (.spT (.lf 23405414 23405414) (.lf 24380006 27343725)))) (.spT (.spC (.spT (.spC (.spT (.lf 11570764 11570764) (.lf 12082728 13523023)) (.spT (.lf 11551746 11551746) (.lf 12065021 13505315))) (.lf 18116151 18116151)) (.spT (.spC (.spT (.lf 11532820 11532820) (.lf 12047427 13481368)) (.spT (.lf 11513985 11513985) (.lf 12023874 13457815))) (.lf 18074424 18074424))) (.spC (.spT (.lf 23360076 23360076) (.lf 24346619 27293770)) (.spT (.lf 23315251 23315251) (.lf 24310955 27246218))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11495241 11495241) (.lf 12006258 13433604)) (.spT (.lf 11476586 11476586) (.lf 11994510 13415982))) (.lf 18033141 18033141)) (.spT (.spC (.spT (.lf 11458020 11458020) (.lf 11977003 13398014)) (.spT (.lf 11439543 11439543) (.lf 11959424 13374576))) (.lf 17992293 17992293))) (.spC (.spT (.lf 23270932 23270932) (.lf 24263496 27189271)) (.spT (.lf 23227112 23227112) (.lf 24227971 27141905)))) (.spT (.spC (.spT (.spC (.spT (.lf 11421154 11421154) (.lf 11947748 13354105)) (.spT (.lf 11402853 11402853) (.lf 11930212 13336570))) (.lf 17951876 17951876)) (.spT (.spC (.spT (.lf 11384638 11384638) (.lf 11909098 13311445)) (.spT (.lf 11366509 11366509) (.lf 11891678 13294026))) (.lf 17911884 17911884))) (.spC (.spT (.lf 23183783 23183783) (.lf 24180604 27096901)) (.spT (.lf 23140940 23140940) (.lf 24145218 27037924)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩) (by decide +kernel) c4_B2a_sub_75_p0 c4_B2a_sub_75_p1) c4_B2a_sub_75_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩) (by decide +kernel) c4_B2a_sub_75_p3 c4_B2a_sub_75_p4) c4_B2a_sub_75_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩) (by decide +kernel) c4_B2a_sub_75_p6 c4_B2a_sub_75_p7) c4_B2a_sub_75_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩) (by decide +kernel) c4_B2a_sub_75_p9 c4_B2a_sub_75_p10) c4_B2a_sub_75_p11)))

private theorem c4_B2a_sub_76_p0 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11348466 11348466) (.lf 11880800 13280178)) (.spT (.lf 11330507 11330507) (.lf 11863430 13257018))) (.lf 17872309 17872309)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_76_p1 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11312633 11312633) (.lf 11851780 13244869)) (.spT (.lf 11294843 11294843) (.lf 11828677 13215991))) (.lf 17833147 17833147)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_76_p2 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23098576 23098576) (.lf 24111369 26993081)) (.spT (.lf 23056683 23056683) (.lf 24076101 26946058))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_76_p3 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11277136 11277136) (.lf 11817171 13201415)) (.spT (.lf 11259512 11259512) (.lf 11794113 13178357))) (.lf 17794393 17794393)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_76_p4 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11241970 11241970) (.lf 11782542 13154771)) (.spT (.lf 11224509 11224509) (.lf 11765291 13131770))) (.lf 17756039 17756039)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_76_p5 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23015256 23015256) (.lf 24029078 26889736)) (.spT (.lf 22974287 22974287) (.lf 23993947 26842896))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_76_p6 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11207129 11207129) (.lf 11749502 13116027)) (.spT (.lf 11189829 11189829) (.lf 11726554 13093079))) (.lf 17718081 17718081)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_76_p7 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11172610 11172610) (.lf 11715180 13076822)) (.spT (.lf 11155470 11155470) (.lf 11703739 13059662))) (.lf 17680514 17680514)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_76_p8 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22933771 22933771) (.lf 23963113 26793755)) (.spT (.lf 22893702 22893702) (.lf 23927993 26746929))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_76_p9 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11138408 11138408) (.lf 11680881 13034835)) (.spT (.lf 11121425 11121425) (.lf 11669462 13023417))) (.lf 17643332 17643332)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_76_p10 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11104519 11104519) (.lf 11658111 12998882)) (.spT (.lf 11087691 11087691) (.lf 11635319 12987486))) (.lf 17606531 17606531)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_76_p11 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22854073 22854073) (.lf 23893011 26702753)) (.spT (.lf 22814879 22814879) (.lf 23858029 26656110))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_76 :
    evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11348466 11348466) (.lf 11880800 13280178)) (.spT (.lf 11330507 11330507) (.lf 11863430 13257018))) (.lf 17872309 17872309)) (.spT (.spC (.spT (.lf 11312633 11312633) (.lf 11851780 13244869)) (.spT (.lf 11294843 11294843) (.lf 11828677 13215991))) (.lf 17833147 17833147))) (.spC (.spT (.lf 23098576 23098576) (.lf 24111369 26993081)) (.spT (.lf 23056683 23056683) (.lf 24076101 26946058)))) (.spT (.spC (.spT (.spC (.spT (.lf 11277136 11277136) (.lf 11817171 13201415)) (.spT (.lf 11259512 11259512) (.lf 11794113 13178357))) (.lf 17794393 17794393)) (.spT (.spC (.spT (.lf 11241970 11241970) (.lf 11782542 13154771)) (.spT (.lf 11224509 11224509) (.lf 11765291 13131770))) (.lf 17756039 17756039))) (.spC (.spT (.lf 23015256 23015256) (.lf 24029078 26889736)) (.spT (.lf 22974287 22974287) (.lf 23993947 26842896))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11207129 11207129) (.lf 11749502 13116027)) (.spT (.lf 11189829 11189829) (.lf 11726554 13093079))) (.lf 17718081 17718081)) (.spT (.spC (.spT (.lf 11172610 11172610) (.lf 11715180 13076822)) (.spT (.lf 11155470 11155470) (.lf 11703739 13059662))) (.lf 17680514 17680514))) (.spC (.spT (.lf 22933771 22933771) (.lf 23963113 26793755)) (.spT (.lf 22893702 22893702) (.lf 23927993 26746929)))) (.spT (.spC (.spT (.spC (.spT (.lf 11138408 11138408) (.lf 11680881 13034835)) (.spT (.lf 11121425 11121425) (.lf 11669462 13023417))) (.lf 17643332 17643332)) (.spT (.spC (.spT (.lf 11104519 11104519) (.lf 11658111 12998882)) (.spT (.lf 11087691 11087691) (.lf 11635319 12987486))) (.lf 17606531 17606531))) (.spC (.spT (.lf 22854073 22854073) (.lf 23893011 26702753)) (.spT (.lf 22814879 22814879) (.lf 23858029 26656110)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩) (by decide +kernel) c4_B2a_sub_76_p0 c4_B2a_sub_76_p1) c4_B2a_sub_76_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩) (by decide +kernel) c4_B2a_sub_76_p3 c4_B2a_sub_76_p4) c4_B2a_sub_76_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩) (by decide +kernel) c4_B2a_sub_76_p6 c4_B2a_sub_76_p7) c4_B2a_sub_76_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩) (by decide +kernel) c4_B2a_sub_76_p9 c4_B2a_sub_76_p10) c4_B2a_sub_76_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11971455 11971455) (.lf 12449731 13965274)) (.spT (.lf 11950454 11950454) (.lf 12425391 13940934))) (.lf 18559217 18559217)) (.spT (.spC (.spT (.lf 11929560 11929560) (.lf 12413328 13927390)) (.spT (.lf 11908772 11908772) (.lf 12389060 13903122))) (.lf 18512694 18512694))) (.spC (.spT (.lf 23837838 23837838) (.lf 24783156 27853916)) (.spT (.lf 23787527 23787527) (.lf 24734799 27793469)))) (.spT (.spC (.spT (.spC (.spT (.lf 11888088 11888088) (.lf 12370976 13871797)) (.spT (.lf 11867508 11867508) (.lf 12358872 13853640))) (.lf 18466683 18466683)) (.spT (.spC (.spT (.lf 11847031 11847031) (.lf 12328743 13827938)) (.spT (.lf 11826656 11826656) (.lf 12316668 13809825))) (.lf 18421176 18421176))) (.spC (.spT (.lf 23737801 23737801) (.lf 24681796 27732501)) (.spT (.lf 23688653 23688653) (.lf 24645676 27684341))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11806383 11806383) (.lf 12292623 13786023)) (.spT (.lf 11786211 11786211) (.lf 12280583 13761943))) (.lf 18376167 18376167)) (.spT (.spC (.spT (.lf 11766139 11766139) (.lf 12262629 13742221)) (.spT (.lf 11746166 11746166) (.lf 12232588 13712180))) (.lf 18331647 18331647))) (.spC (.spT (.lf 23640073 23640073) (.lf 24599874 27618615)) (.spT (.lf 23592053 23592053) (.lf 24551874 27558615)))) (.spT (.spC (.spT (.spC (.spT (.lf 11726292 11726292) (.lf 12224717 13695312)) (.spT (.lf 11706515 11706515) (.lf 12206749 13677343))) (.lf 18287610 18287610)) (.spT (.spC (.spT (.lf 11686836 11686836) (.lf 12188955 13651973)) (.spT (.lf 11667254 11667254) (.lf 12165055 13634048))) (.lf 18244049 18244049))) (.spC (.spT (.lf 23544585 23544585) (.lf 24511157 27511051)) (.spT (.lf 23497662 23497662) (.lf 24463284 27451210)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11647767 11647767) (.lf 12157118 13608030)) (.spT (.lf 11628375 11628375) (.lf 12133281 13596112))) (.lf 18200956 18200956)) (.spT (.spC (.spT (.lf 11609078 11609078) (.lf 12112288 13564908)) (.spT (.lf 11589875 11589875) (.lf 12100448 13547148))) (.lf 18158326 18158326))) (.spC (.spT (.lf 23451274 23451274) (.lf 24427670 27403304)) (.spT (.lf 23405414 23405414) (.lf 24380006 27343725)))) (.spT (.spC (.spT (.spC (.spT (.lf 11570764 11570764) (.lf 12082728 13523023)) (.spT (.lf 11551746 11551746) (.lf 12065021 13505315))) (.lf 18116151 18116151)) (.spT (.spC (.spT (.lf 11532820 11532820) (.lf 12047427 13481368)) (.spT (.lf 11513985 11513985) (.lf 12023874 13457815))) (.lf 18074424 18074424))) (.spC (.spT (.lf 23360076 23360076) (.lf 24346619 27293770)) (.spT (.lf 23315251 23315251) (.lf 24310955 27246218))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11495241 11495241) (.lf 12006258 13433604)) (.spT (.lf 11476586 11476586) (.lf 11994510 13415982))) (.lf 18033141 18033141)) (.spT (.spC (.spT (.lf 11458020 11458020) (.lf 11977003 13398014)) (.spT (.lf 11439543 11439543) (.lf 11959424 13374576))) (.lf 17992293 17992293))) (.spC (.spT (.lf 23270932 23270932) (.lf 24263496 27189271)) (.spT (.lf 23227112 23227112) (.lf 24227971 27141905)))) (.spT (.spC (.spT (.spC (.spT (.lf 11421154 11421154) (.lf 11947748 13354105)) (.spT (.lf 11402853 11402853) (.lf 11930212 13336570))) (.lf 17951876 17951876)) (.spT (.spC (.spT (.lf 11384638 11384638) (.lf 11909098 13311445)) (.spT (.lf 11366509 11366509) (.lf 11891678 13294026))) (.lf 17911884 17911884))) (.spC (.spT (.lf 23183783 23183783) (.lf 24180604 27096901)) (.spT (.lf 23140940 23140940) (.lf 24145218 27037924)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11348466 11348466) (.lf 11880800 13280178)) (.spT (.lf 11330507 11330507) (.lf 11863430 13257018))) (.lf 17872309 17872309)) (.spT (.spC (.spT (.lf 11312633 11312633) (.lf 11851780 13244869)) (.spT (.lf 11294843 11294843) (.lf 11828677 13215991))) (.lf 17833147 17833147))) (.spC (.spT (.lf 23098576 23098576) (.lf 24111369 26993081)) (.spT (.lf 23056683 23056683) (.lf 24076101 26946058)))) (.spT (.spC (.spT (.spC (.spT (.lf 11277136 11277136) (.lf 11817171 13201415)) (.spT (.lf 11259512 11259512) (.lf 11794113 13178357))) (.lf 17794393 17794393)) (.spT (.spC (.spT (.lf 11241970 11241970) (.lf 11782542 13154771)) (.spT (.lf 11224509 11224509) (.lf 11765291 13131770))) (.lf 17756039 17756039))) (.spC (.spT (.lf 23015256 23015256) (.lf 24029078 26889736)) (.spT (.lf 22974287 22974287) (.lf 23993947 26842896))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11207129 11207129) (.lf 11749502 13116027)) (.spT (.lf 11189829 11189829) (.lf 11726554 13093079))) (.lf 17718081 17718081)) (.spT (.spC (.spT (.lf 11172610 11172610) (.lf 11715180 13076822)) (.spT (.lf 11155470 11155470) (.lf 11703739 13059662))) (.lf 17680514 17680514))) (.spC (.spT (.lf 22933771 22933771) (.lf 23963113 26793755)) (.spT (.lf 22893702 22893702) (.lf 23927993 26746929)))) (.spT (.spC (.spT (.spC (.spT (.lf 11138408 11138408) (.lf 11680881 13034835)) (.spT (.lf 11121425 11121425) (.lf 11669462 13023417))) (.lf 17643332 17643332)) (.spT (.spC (.spT (.lf 11104519 11104519) (.lf 11658111 12998882)) (.spT (.lf 11087691 11087691) (.lf 11635319 12987486))) (.lf 17606531 17606531))) (.spC (.spT (.lf 22854073 22854073) (.lf 23893011 26702753)) (.spT (.lf 22814879 22814879) (.lf 23858029 26656110)))))) = true) :=
  ⟨c4_B2a_sub_74, c4_B2a_sub_75, c4_B2a_sub_76⟩
