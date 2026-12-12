-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P07_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:41:23.453452+00:00
-- url     : https://prove2.me/submissions/1a4348ad-bf69-4f99-ac77-2eeae8582883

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_148_p0 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17021277 17520183) (.lf 23172781 23172781)) (.spT (.lf 17004687 17503744) (.lf 23141776 23141776))) (.spC (.spT (.lf 29062064 29062064) (.lf 31349201 32382894)) (.spT (.lf 29023180 29023180) (.lf 31303279 32336972)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_148_p1 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16910846 17468358) (.lf 23111029 23111029)) (.spT (.lf 16886123 17443747) (.lf 23080538 23080538))) (.spC (.spT (.lf 28984619 28984619) (.lf 31272754 32290781)) (.spT (.lf 28946379 28946379) (.lf 31226922 32244948)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_148_p2 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16877769 17430339) (.lf 23050301 23050301)) (.spT (.lf 16844901 17397621) (.lf 23020316 23020316))) (.spC (.spT (.lf 28908457 28908457) (.lf 31196427 32204261)) (.spT (.lf 28870851 28870851) (.lf 31165962 32173795)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_148_p3 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16828435 17369173) (.lf 22990581 22990581)) (.spT (.lf 16735265 17343260) (.lf 22961094 22961094))) (.spC (.spT (.lf 28833559 28833559) (.lf 31120353 32115392)) (.spT (.lf 28796579 28796579) (.lf 31074744 32069783)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_148_p4 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16787260 17328595) (.lf 22931854 22931854)) (.spT (.lf 16770899 17302744) (.lf 22902858 22902858))) (.spC (.spT (.lf 28759907 28759907) (.lf 31044211 32023568)) (.spT (.lf 28723542 28723542) (.lf 31013879 31978071)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_148_p5 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16746316 17275921) (.lf 22874105 22874105)) (.spT (.lf 16729994 17259673) (.lf 22845593 22845593))) (.spC (.spT (.lf 28687481 28687481) (.lf 30968493 31935053)) (.spT (.lf 28651723 28651723) (.lf 30938236 31904795)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_148_p6 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16629178 17223399) (.lf 22817321 22817321)) (.spT (.lf 16689177 17207191) (.lf 22789286 22789286))) (.spC (.spT (.lf 28616265 28616265) (.lf 30892938 31846767)) (.spT (.lf 28581105 28581105) (.lf 30877846 31816583)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_148_p7 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16596747 17179029) (.lf 22761487 22761487)) (.spT (.lf 16656629 17162852) (.lf 22733922 22733922))) (.spC (.spT (.lf 28546241 28546241) (.lf 30832688 31773876)) (.spT (.lf 28511671 28511671) (.lf 30787501 31713627)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_148 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17021277 17520183) (.lf 23172781 23172781)) (.spT (.lf 17004687 17503744) (.lf 23141776 23141776))) (.spC (.spT (.lf 29062064 29062064) (.lf 31349201 32382894)) (.spT (.lf 29023180 29023180) (.lf 31303279 32336972)))) (.spT (.spC (.spT (.lf 16910846 17468358) (.lf 23111029 23111029)) (.spT (.lf 16886123 17443747) (.lf 23080538 23080538))) (.spC (.spT (.lf 28984619 28984619) (.lf 31272754 32290781)) (.spT (.lf 28946379 28946379) (.lf 31226922 32244948))))) (.spC (.spT (.spC (.spT (.lf 16877769 17430339) (.lf 23050301 23050301)) (.spT (.lf 16844901 17397621) (.lf 23020316 23020316))) (.spC (.spT (.lf 28908457 28908457) (.lf 31196427 32204261)) (.spT (.lf 28870851 28870851) (.lf 31165962 32173795)))) (.spT (.spC (.spT (.lf 16828435 17369173) (.lf 22990581 22990581)) (.spT (.lf 16735265 17343260) (.lf 22961094 22961094))) (.spC (.spT (.lf 28833559 28833559) (.lf 31120353 32115392)) (.spT (.lf 28796579 28796579) (.lf 31074744 32069783)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16787260 17328595) (.lf 22931854 22931854)) (.spT (.lf 16770899 17302744) (.lf 22902858 22902858))) (.spC (.spT (.lf 28759907 28759907) (.lf 31044211 32023568)) (.spT (.lf 28723542 28723542) (.lf 31013879 31978071)))) (.spT (.spC (.spT (.lf 16746316 17275921) (.lf 22874105 22874105)) (.spT (.lf 16729994 17259673) (.lf 22845593 22845593))) (.spC (.spT (.lf 28687481 28687481) (.lf 30968493 31935053)) (.spT (.lf 28651723 28651723) (.lf 30938236 31904795))))) (.spC (.spT (.spC (.spT (.lf 16629178 17223399) (.lf 22817321 22817321)) (.spT (.lf 16689177 17207191) (.lf 22789286 22789286))) (.spC (.spT (.lf 28616265 28616265) (.lf 30892938 31846767)) (.spT (.lf 28581105 28581105) (.lf 30877846 31816583)))) (.spT (.spC (.spT (.lf 16596747 17179029) (.lf 22761487 22761487)) (.spT (.lf 16656629 17162852) (.lf 22733922 22733922))) (.spC (.spT (.lf 28546241 28546241) (.lf 30832688 31773876)) (.spT (.lf 28511671 28511671) (.lf 30787501 31713627))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) c4_B1b_sub_148_p0 c4_B1b_sub_148_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) c4_B1b_sub_148_p2 c4_B1b_sub_148_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) c4_B1b_sub_148_p4 c4_B1b_sub_148_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) c4_B1b_sub_148_p6 c4_B1b_sub_148_p7)))

private theorem c4_B1b_sub_149_p0 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16557020 17127029) (.lf 22706589 22706589)) (.spT (.lf 16540882 17110892) (.lf 22679488 22679488))) (.spC (.spT (.lf 28477392 28477392) (.lf 30758884 31686942)) (.spT (.lf 28443403 28443403) (.lf 30743858 31656889)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_149_p1 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16524713 17092752) (.lf 22652616 22652616)) (.spT (.lf 16584335 17076646) (.lf 22625971 22625971))) (.spC (.spT (.lf 28409701 28409701) (.lf 30683870 31602094)) (.spT (.lf 28376285 28376285) (.lf 30653876 31572100)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_149_p2 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16560041 17052864) (.lf 22599553 22599553)) (.spT (.lf 16468358 17017930) (.lf 22573359 22573359))) (.spC (.spT (.lf 28343153 28343153) (.lf 30624021 31526831)) (.spT (.lf 28310302 28310302) (.lf 30609060 31496910)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_149_p3 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16452244 17008794) (.lf 22547389 22547389)) (.spT (.lf 16436209 16973928) (.lf 22521640 22521640))) (.spC (.spT (.lf 28277731 28277731) (.lf 30564237 31454505)) (.spT (.lf 28245438 28245438) (.lf 30519444 31394780)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_149_p4 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16412206 16965928) (.lf 22496110 22496110)) (.spT (.lf 16396210 16931147) (.lf 22470800 22470800))) (.spC (.spT (.lf 28213421 28213421) (.lf 30489856 31371930)) (.spT (.lf 28181677 28181677) (.lf 30460066 31327245)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_149_p5 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16380182 16925297) (.lf 22445706 22445706)) (.spT (.lf 16364217 16890584) (.lf 22420829 22420829))) (.spC (.spT (.lf 28150207 28150207) (.lf 30430364 31299971)) (.spT (.lf 28119006 28119006) (.lf 30400632 31255373)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_149_p6 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16348221 16869442) (.lf 22396165 22396165)) (.spT (.lf 16332287 16853509) (.lf 22371714 22371714))) (.spC (.spT (.lf 28088074 28088074) (.lf 30370987 31223817)) (.spT (.lf 28057410 28057410) (.lf 30356151 31194143)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_149_p7 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16316322 16837842) (.lf 22347475 22347475)) (.spT (.lf 16300419 16821939) (.lf 22323446 22323446))) (.spC (.spT (.lf 28027010 28027010) (.lf 30311727 31141666)) (.spT (.lf 27996874 27996874) (.lf 30282111 31112050)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_149 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16557020 17127029) (.lf 22706589 22706589)) (.spT (.lf 16540882 17110892) (.lf 22679488 22679488))) (.spC (.spT (.lf 28477392 28477392) (.lf 30758884 31686942)) (.spT (.lf 28443403 28443403) (.lf 30743858 31656889)))) (.spT (.spC (.spT (.lf 16524713 17092752) (.lf 22652616 22652616)) (.spT (.lf 16584335 17076646) (.lf 22625971 22625971))) (.spC (.spT (.lf 28409701 28409701) (.lf 30683870 31602094)) (.spT (.lf 28376285 28376285) (.lf 30653876 31572100))))) (.spC (.spT (.spC (.spT (.lf 16560041 17052864) (.lf 22599553 22599553)) (.spT (.lf 16468358 17017930) (.lf 22573359 22573359))) (.spC (.spT (.lf 28343153 28343153) (.lf 30624021 31526831)) (.spT (.lf 28310302 28310302) (.lf 30609060 31496910)))) (.spT (.spC (.spT (.lf 16452244 17008794) (.lf 22547389 22547389)) (.spT (.lf 16436209 16973928) (.lf 22521640 22521640))) (.spC (.spT (.lf 28277731 28277731) (.lf 30564237 31454505)) (.spT (.lf 28245438 28245438) (.lf 30519444 31394780)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16412206 16965928) (.lf 22496110 22496110)) (.spT (.lf 16396210 16931147) (.lf 22470800 22470800))) (.spC (.spT (.lf 28213421 28213421) (.lf 30489856 31371930)) (.spT (.lf 28181677 28181677) (.lf 30460066 31327245)))) (.spT (.spC (.spT (.lf 16380182 16925297) (.lf 22445706 22445706)) (.spT (.lf 16364217 16890584) (.lf 22420829 22420829))) (.spC (.spT (.lf 28150207 28150207) (.lf 30430364 31299971)) (.spT (.lf 28119006 28119006) (.lf 30400632 31255373))))) (.spC (.spT (.spC (.spT (.lf 16348221 16869442) (.lf 22396165 22396165)) (.spT (.lf 16332287 16853509) (.lf 22371714 22371714))) (.spC (.spT (.lf 28088074 28088074) (.lf 30370987 31223817)) (.spT (.lf 28057410 28057410) (.lf 30356151 31194143)))) (.spT (.spC (.spT (.lf 16316322 16837842) (.lf 22347475 22347475)) (.spT (.lf 16300419 16821939) (.lf 22323446 22323446))) (.spC (.spT (.lf 28027010 28027010) (.lf 30311727 31141666)) (.spT (.lf 27996874 27996874) (.lf 30282111 31112050))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) c4_B1b_sub_149_p0 c4_B1b_sub_149_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) c4_B1b_sub_149_p2 c4_B1b_sub_149_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) c4_B1b_sub_149_p4 c4_B1b_sub_149_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) c4_B1b_sub_149_p6 c4_B1b_sub_149_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17021277 17520183) (.lf 23172781 23172781)) (.spT (.lf 17004687 17503744) (.lf 23141776 23141776))) (.spC (.spT (.lf 29062064 29062064) (.lf 31349201 32382894)) (.spT (.lf 29023180 29023180) (.lf 31303279 32336972)))) (.spT (.spC (.spT (.lf 16910846 17468358) (.lf 23111029 23111029)) (.spT (.lf 16886123 17443747) (.lf 23080538 23080538))) (.spC (.spT (.lf 28984619 28984619) (.lf 31272754 32290781)) (.spT (.lf 28946379 28946379) (.lf 31226922 32244948))))) (.spC (.spT (.spC (.spT (.lf 16877769 17430339) (.lf 23050301 23050301)) (.spT (.lf 16844901 17397621) (.lf 23020316 23020316))) (.spC (.spT (.lf 28908457 28908457) (.lf 31196427 32204261)) (.spT (.lf 28870851 28870851) (.lf 31165962 32173795)))) (.spT (.spC (.spT (.lf 16828435 17369173) (.lf 22990581 22990581)) (.spT (.lf 16735265 17343260) (.lf 22961094 22961094))) (.spC (.spT (.lf 28833559 28833559) (.lf 31120353 32115392)) (.spT (.lf 28796579 28796579) (.lf 31074744 32069783)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16787260 17328595) (.lf 22931854 22931854)) (.spT (.lf 16770899 17302744) (.lf 22902858 22902858))) (.spC (.spT (.lf 28759907 28759907) (.lf 31044211 32023568)) (.spT (.lf 28723542 28723542) (.lf 31013879 31978071)))) (.spT (.spC (.spT (.lf 16746316 17275921) (.lf 22874105 22874105)) (.spT (.lf 16729994 17259673) (.lf 22845593 22845593))) (.spC (.spT (.lf 28687481 28687481) (.lf 30968493 31935053)) (.spT (.lf 28651723 28651723) (.lf 30938236 31904795))))) (.spC (.spT (.spC (.spT (.lf 16629178 17223399) (.lf 22817321 22817321)) (.spT (.lf 16689177 17207191) (.lf 22789286 22789286))) (.spC (.spT (.lf 28616265 28616265) (.lf 30892938 31846767)) (.spT (.lf 28581105 28581105) (.lf 30877846 31816583)))) (.spT (.spC (.spT (.lf 16596747 17179029) (.lf 22761487 22761487)) (.spT (.lf 16656629 17162852) (.lf 22733922 22733922))) (.spC (.spT (.lf 28546241 28546241) (.lf 30832688 31773876)) (.spT (.lf 28511671 28511671) (.lf 30787501 31713627))))))) = true) ∧
    (evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16557020 17127029) (.lf 22706589 22706589)) (.spT (.lf 16540882 17110892) (.lf 22679488 22679488))) (.spC (.spT (.lf 28477392 28477392) (.lf 30758884 31686942)) (.spT (.lf 28443403 28443403) (.lf 30743858 31656889)))) (.spT (.spC (.spT (.lf 16524713 17092752) (.lf 22652616 22652616)) (.spT (.lf 16584335 17076646) (.lf 22625971 22625971))) (.spC (.spT (.lf 28409701 28409701) (.lf 30683870 31602094)) (.spT (.lf 28376285 28376285) (.lf 30653876 31572100))))) (.spC (.spT (.spC (.spT (.lf 16560041 17052864) (.lf 22599553 22599553)) (.spT (.lf 16468358 17017930) (.lf 22573359 22573359))) (.spC (.spT (.lf 28343153 28343153) (.lf 30624021 31526831)) (.spT (.lf 28310302 28310302) (.lf 30609060 31496910)))) (.spT (.spC (.spT (.lf 16452244 17008794) (.lf 22547389 22547389)) (.spT (.lf 16436209 16973928) (.lf 22521640 22521640))) (.spC (.spT (.lf 28277731 28277731) (.lf 30564237 31454505)) (.spT (.lf 28245438 28245438) (.lf 30519444 31394780)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16412206 16965928) (.lf 22496110 22496110)) (.spT (.lf 16396210 16931147) (.lf 22470800 22470800))) (.spC (.spT (.lf 28213421 28213421) (.lf 30489856 31371930)) (.spT (.lf 28181677 28181677) (.lf 30460066 31327245)))) (.spT (.spC (.spT (.lf 16380182 16925297) (.lf 22445706 22445706)) (.spT (.lf 16364217 16890584) (.lf 22420829 22420829))) (.spC (.spT (.lf 28150207 28150207) (.lf 30430364 31299971)) (.spT (.lf 28119006 28119006) (.lf 30400632 31255373))))) (.spC (.spT (.spC (.spT (.lf 16348221 16869442) (.lf 22396165 22396165)) (.spT (.lf 16332287 16853509) (.lf 22371714 22371714))) (.spC (.spT (.lf 28088074 28088074) (.lf 30370987 31223817)) (.spT (.lf 28057410 28057410) (.lf 30356151 31194143)))) (.spT (.spC (.spT (.lf 16316322 16837842) (.lf 22347475 22347475)) (.spT (.lf 16300419 16821939) (.lf 22323446 22323446))) (.spC (.spT (.lf 28027010 28027010) (.lf 30311727 31141666)) (.spT (.lf 27996874 27996874) (.lf 30282111 31112050))))))) = true) :=
  ⟨c4_B1b_sub_148, c4_B1b_sub_149⟩
