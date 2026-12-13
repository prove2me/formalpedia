-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:45:46.378236+00:00
-- url     : https://prove2.me/submissions/205d773a-191a-4c77-9ff5-7d9b5ab970c7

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
import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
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

private theorem c4_B10_sub_103_p0 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16098796 17066575) (.lf 18733144 19847276)) (.spT (.lf 16098796 17048227) (.lf 18733144 19828928))) (.lf 29070281 30840462)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p1 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16178198 17100918) (.lf 18740356 19809485)) (.spT (.lf 16170317 17074853) (.lf 18731227 19782100))) (.lf 29070281 30793725)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p2 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16112834 17000448) (.lf 18749479 19783574)) (.spT (.lf 16186074 17055431) (.lf 18749479 19765317))) (.lf 29163747 30758683)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p3 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16106657 17027309) (.lf 18742291 19736156)) (.spT (.lf 16106657 17008952) (.lf 18742291 19717799))) (.lf 29084475 30621098)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p4 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16106657 16992239) (.lf 18742291 19701086)) (.spT (.lf 16114544 16981734) (.lf 18751470 19691908))) (.lf 29084475 30586028)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p5 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16114521 16971546) (.lf 18751443 19681716)) (.spT (.lf 16114521 16953180) (.lf 18751443 19663350))) (.lf 29098677 30553607)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p6 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16122413 16941802) (.lf 18760626 19653299)) (.spT (.lf 16130304 16922109) (.lf 18769809 19634933))) (.lf 29098677 30506825)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p7 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16128600 16912148) (.lf 18767825 19624686)) (.spT (.lf 16194020 16886045) (.lf 18758684 19597261))) (.lf 29112892 30474372)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p8 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16201915 16874435) (.lf 18767830 19586973)) (.spT (.lf 16209811 16863967) (.lf 18776976 19577827))) (.lf 29127086 30441949)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p9 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16144324 16845816) (.lf 18786122 19560998)) (.spT (.lf 16144324 16827524) (.lf 18786122 19542706))) (.lf 29173914 30360000)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p10 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16152199 16825043) (.lf 18795286 19541549)) (.spT (.lf 16152199 16806741) (.lf 18795286 19523248))) (.lf 29188146 30327517)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p11 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16181973 16789490) (.lf 18787233 19504832)) (.spT (.lf 16153166 16778985) (.lf 18796411 19495654))) (.lf 29155531 30248120)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p12 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16189882 16796285) (.lf 18796416 19476243)) (.spT (.lf 16161061 16749064) (.lf 18805598 19467060))) (.lf 29169781 30215599)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p13 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16198517 16767130) (.lf 18806441 19448517)) (.spT (.lf 16198517 16748710) (.lf 18806441 19430097))) (.lf 29184024 30183037)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p14 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16169673 16709688) (.lf 18815620 19429133)) (.spT (.lf 16206422 16728009) (.lf 18815620 19410705))) (.lf 29198267 30150464)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_103_p15 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16212680 16707646) (.lf 18822885 19391378)) (.spT (.lf 16249444 16707646) (.lf 18822885 19391378))) (.lf 29212531 30117854)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_103 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16098796 17066575) (.lf 18733144 19847276)) (.spT (.lf 16098796 17048227) (.lf 18733144 19828928))) (.lf 29070281 30840462)) (.spT (.spC (.spT (.lf 16178198 17100918) (.lf 18740356 19809485)) (.spT (.lf 16170317 17074853) (.lf 18731227 19782100))) (.lf 29070281 30793725))) (.spC (.spT (.spC (.spT (.lf 16112834 17000448) (.lf 18749479 19783574)) (.spT (.lf 16186074 17055431) (.lf 18749479 19765317))) (.lf 29163747 30758683)) (.spT (.spC (.spT (.lf 16106657 17027309) (.lf 18742291 19736156)) (.spT (.lf 16106657 17008952) (.lf 18742291 19717799))) (.lf 29084475 30621098)))) (.spC (.spC (.spT (.spC (.spT (.lf 16106657 16992239) (.lf 18742291 19701086)) (.spT (.lf 16114544 16981734) (.lf 18751470 19691908))) (.lf 29084475 30586028)) (.spT (.spC (.spT (.lf 16114521 16971546) (.lf 18751443 19681716)) (.spT (.lf 16114521 16953180) (.lf 18751443 19663350))) (.lf 29098677 30553607))) (.spC (.spT (.spC (.spT (.lf 16122413 16941802) (.lf 18760626 19653299)) (.spT (.lf 16130304 16922109) (.lf 18769809 19634933))) (.lf 29098677 30506825)) (.spT (.spC (.spT (.lf 16128600 16912148) (.lf 18767825 19624686)) (.spT (.lf 16194020 16886045) (.lf 18758684 19597261))) (.lf 29112892 30474372))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16201915 16874435) (.lf 18767830 19586973)) (.spT (.lf 16209811 16863967) (.lf 18776976 19577827))) (.lf 29127086 30441949)) (.spT (.spC (.spT (.lf 16144324 16845816) (.lf 18786122 19560998)) (.spT (.lf 16144324 16827524) (.lf 18786122 19542706))) (.lf 29173914 30360000))) (.spC (.spT (.spC (.spT (.lf 16152199 16825043) (.lf 18795286 19541549)) (.spT (.lf 16152199 16806741) (.lf 18795286 19523248))) (.lf 29188146 30327517)) (.spT (.spC (.spT (.lf 16181973 16789490) (.lf 18787233 19504832)) (.spT (.lf 16153166 16778985) (.lf 18796411 19495654))) (.lf 29155531 30248120)))) (.spC (.spC (.spT (.spC (.spT (.lf 16189882 16796285) (.lf 18796416 19476243)) (.spT (.lf 16161061 16749064) (.lf 18805598 19467060))) (.lf 29169781 30215599)) (.spT (.spC (.spT (.lf 16198517 16767130) (.lf 18806441 19448517)) (.spT (.lf 16198517 16748710) (.lf 18806441 19430097))) (.lf 29184024 30183037))) (.spC (.spT (.spC (.spT (.lf 16169673 16709688) (.lf 18815620 19429133)) (.spT (.lf 16206422 16728009) (.lf 18815620 19410705))) (.lf 29198267 30150464)) (.spT (.spC (.spT (.lf 16212680 16707646) (.lf 18822885 19391378)) (.spT (.lf 16249444 16707646) (.lf 18822885 19391378))) (.lf 29212531 30117854)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B10_sub_103_p0 c4_B10_sub_103_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B10_sub_103_p2 c4_B10_sub_103_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B10_sub_103_p4 c4_B10_sub_103_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B10_sub_103_p6 c4_B10_sub_103_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B10_sub_103_p8 c4_B10_sub_103_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B10_sub_103_p10 c4_B10_sub_103_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B10_sub_103_p12 c4_B10_sub_103_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B10_sub_103_p14 c4_B10_sub_103_p15))))

private theorem c4_B10_sub_104_p0 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16220339 16687857) (.lf 18831777 19372856)) (.spT (.lf 16220339 16669502) (.lf 18831777 19354502))) (.lf 29226330 30086045)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p1 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16236167 16668309) (.lf 18850153 19355928)) (.spT (.lf 16244076 16657818) (.lf 18859335 19346747))) (.lf 29240600 30065166)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p2 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16236191 16639596) (.lf 18850180 19327219)) (.spT (.lf 16252015 16655456) (.lf 18868553 19308846))) (.lf 29348959 30032505)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p3 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16244122 16612144) (.lf 18859389 19301080)) (.spT (.lf 16259955 16609523) (.lf 18877771 19301080))) (.lf 29363297 30011596)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p4 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16267894 16625556) (.lf 18886988 19281539)) (.spT (.lf 16267894 16607166) (.lf 18886988 19263149))) (.lf 29377634 29978894)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p5 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16268864 16597720) (.lf 18888115 19253861)) (.spT (.lf 16276812 16587196) (.lf 18897342 19244634))) (.lf 29359212 29913461)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p6 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16284756 16575636) (.lf 18906565 19234372)) (.spT (.lf 16284756 16566404) (.lf 18906565 19225140))) (.lf 29373540 29880710)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p7 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16292711 16557389) (.lf 18915801 19217424)) (.spT (.lf 16300667 16546854) (.lf 18925037 19208188))) (.lf 29387890 29859727)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p8 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16300597 16530037) (.lf 18924956 19191359)) (.spT (.lf 16308556 16519497) (.lf 18934197 19182118))) (.lf 29402114 29791618)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p9 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16316531 16524801) (.lf 18943456 19170225)) (.spT (.lf 16324498 16514259) (.lf 18952705 19160975))) (.lf 29430855 29761355)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p10 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16324502 16485430) (.lf 18952710 19150655)) (.spT (.lf 16332477 16493387) (.lf 18961969 19141396))) (.lf 29459617 29742876)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p11 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16340456 16484373) (.lf 18971232 19133676)) (.spT (.lf 16348434 16473816) (.lf 18980495 19124412))) (.lf 29474009 29721809)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p12 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16356390 16462266) (.lf 18989731 19114153)) (.spT (.lf 16356390 16452994) (.lf 18989731 19104880))) (.lf 29502750 29703338)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p13 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16364376 16442395) (.lf 18999004 19095576)) (.spT (.lf 16372371 16450380) (.lf 19008285 19086294))) (.lf 29531575 29684831)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p14 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16380365 16438793) (.lf 19017566 19075994)) (.spT (.lf 16388367 16428214) (.lf 19026857 19066704))) (.lf 29560429 29618857)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_104_p15 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16396373 16419197) (.lf 19036152 19058976)) (.spT (.lf 16404379 16408613) (.lf 19045447 19049681))) (.lf 29574869 29597694)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_104 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16220339 16687857) (.lf 18831777 19372856)) (.spT (.lf 16220339 16669502) (.lf 18831777 19354502))) (.lf 29226330 30086045)) (.spT (.spC (.spT (.lf 16236167 16668309) (.lf 18850153 19355928)) (.spT (.lf 16244076 16657818) (.lf 18859335 19346747))) (.lf 29240600 30065166))) (.spC (.spT (.spC (.spT (.lf 16236191 16639596) (.lf 18850180 19327219)) (.spT (.lf 16252015 16655456) (.lf 18868553 19308846))) (.lf 29348959 30032505)) (.spT (.spC (.spT (.lf 16244122 16612144) (.lf 18859389 19301080)) (.spT (.lf 16259955 16609523) (.lf 18877771 19301080))) (.lf 29363297 30011596)))) (.spC (.spC (.spT (.spC (.spT (.lf 16267894 16625556) (.lf 18886988 19281539)) (.spT (.lf 16267894 16607166) (.lf 18886988 19263149))) (.lf 29377634 29978894)) (.spT (.spC (.spT (.lf 16268864 16597720) (.lf 18888115 19253861)) (.spT (.lf 16276812 16587196) (.lf 18897342 19244634))) (.lf 29359212 29913461))) (.spC (.spT (.spC (.spT (.lf 16284756 16575636) (.lf 18906565 19234372)) (.spT (.lf 16284756 16566404) (.lf 18906565 19225140))) (.lf 29373540 29880710)) (.spT (.spC (.spT (.lf 16292711 16557389) (.lf 18915801 19217424)) (.spT (.lf 16300667 16546854) (.lf 18925037 19208188))) (.lf 29387890 29859727))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16300597 16530037) (.lf 18924956 19191359)) (.spT (.lf 16308556 16519497) (.lf 18934197 19182118))) (.lf 29402114 29791618)) (.spT (.spC (.spT (.lf 16316531 16524801) (.lf 18943456 19170225)) (.spT (.lf 16324498 16514259) (.lf 18952705 19160975))) (.lf 29430855 29761355))) (.spC (.spT (.spC (.spT (.lf 16324502 16485430) (.lf 18952710 19150655)) (.spT (.lf 16332477 16493387) (.lf 18961969 19141396))) (.lf 29459617 29742876)) (.spT (.spC (.spT (.lf 16340456 16484373) (.lf 18971232 19133676)) (.spT (.lf 16348434 16473816) (.lf 18980495 19124412))) (.lf 29474009 29721809)))) (.spC (.spC (.spT (.spC (.spT (.lf 16356390 16462266) (.lf 18989731 19114153)) (.spT (.lf 16356390 16452994) (.lf 18989731 19104880))) (.lf 29502750 29703338)) (.spT (.spC (.spT (.lf 16364376 16442395) (.lf 18999004 19095576)) (.spT (.lf 16372371 16450380) (.lf 19008285 19086294))) (.lf 29531575 29684831))) (.spC (.spT (.spC (.spT (.lf 16380365 16438793) (.lf 19017566 19075994)) (.spT (.lf 16388367 16428214) (.lf 19026857 19066704))) (.lf 29560429 29618857)) (.spT (.spC (.spT (.lf 16396373 16419197) (.lf 19036152 19058976)) (.spT (.lf 16404379 16408613) (.lf 19045447 19049681))) (.lf 29574869 29597694)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) c4_B10_sub_104_p0 c4_B10_sub_104_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) c4_B10_sub_104_p2 c4_B10_sub_104_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) c4_B10_sub_104_p4 c4_B10_sub_104_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) c4_B10_sub_104_p6 c4_B10_sub_104_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B10_sub_104_p8 c4_B10_sub_104_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B10_sub_104_p10 c4_B10_sub_104_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B10_sub_104_p12 c4_B10_sub_104_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B10_sub_104_p14 c4_B10_sub_104_p15))))

private theorem c4_B10_sub_105_p0 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39830939 44679698) (.lf 45018632 50570808)) (.spT (.lf 39811490 44572666) (.lf 44996651 50460899))) (.spC (.spT (.lf 39792041 44531428) (.lf 44974669 50328944)) (.spT (.lf 39753182 44405328) (.lf 44930748 50197183)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_105_p1 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39733790 44276520) (.lf 44908831 50065549)) (.spT (.lf 39714398 44169758) (.lf 44886913 49955962))) (.spC (.spT (.lf 39695025 44041268) (.lf 44865017 49824650)) (.spT (.lf 39675643 43934559) (.lf 44843111 49715116)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_105_p2 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39549634 43809656) (.lf 44799585 49584603)) (.spT (.lf 39549634 43700282) (.lf 44799585 49475229))) (.spC (.spT (.lf 39530304 43593667) (.lf 44777689 49365791)) (.spT (.lf 39598425 43574630) (.lf 44755836 49256524)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_105_p3 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39511011 43465406) (.lf 44755836 49147299)) (.spT (.lf 39491719 43358913) (.lf 44733982 49038032))) (.spC (.spT (.lf 39472464 43252564) (.lf 44712171 48928914)) (.spT (.lf 39472464 43165235) (.lf 44712171 48841585)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_105_p4 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39453209 43058799) (.lf 44690360 48732380)) (.spT (.lf 39453209 42949745) (.lf 44690360 48623326))) (.spC (.spT (.lf 39521197 42930703) (.lf 44668550 48514272)) (.spT (.lf 39521197 42843460) (.lf 44668550 48427029)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_105_p5 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39521188 42756144) (.lf 44668539 48339711)) (.spT (.lf 39501900 42649868) (.lf 44646739 48230710))) (.spC (.spT (.lf 39501900 42562667) (.lf 44646739 48143510)) (.spT (.lf 39501900 42475467) (.lf 44646739 48056309)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_105_p6 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39458318 42410521) (.lf 44646760 47947766)) (.spT (.lf 39458318 42323320) (.lf 44646760 47860565))) (.spC (.spT (.lf 39458318 42236119) (.lf 44646760 47773364)) (.spT (.lf 39501919 42192519) (.lf 44646760 47686163)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_105_p7 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39501919 42105318) (.lf 44646760 47598963)) (.spT (.lf 39501919 42018118) (.lf 44646760 47511762))) (.spC (.spT (.lf 39501919 41952717) (.lf 44646760 47446361)) (.spT (.lf 39501919 41865516) (.lf 44646760 47359161)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_105 :
    evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39830939 44679698) (.lf 45018632 50570808)) (.spT (.lf 39811490 44572666) (.lf 44996651 50460899))) (.spC (.spT (.lf 39792041 44531428) (.lf 44974669 50328944)) (.spT (.lf 39753182 44405328) (.lf 44930748 50197183)))) (.spC (.spC (.spT (.lf 39733790 44276520) (.lf 44908831 50065549)) (.spT (.lf 39714398 44169758) (.lf 44886913 49955962))) (.spC (.spT (.lf 39695025 44041268) (.lf 44865017 49824650)) (.spT (.lf 39675643 43934559) (.lf 44843111 49715116))))) (.spC (.spC (.spC (.spT (.lf 39549634 43809656) (.lf 44799585 49584603)) (.spT (.lf 39549634 43700282) (.lf 44799585 49475229))) (.spC (.spT (.lf 39530304 43593667) (.lf 44777689 49365791)) (.spT (.lf 39598425 43574630) (.lf 44755836 49256524)))) (.spC (.spC (.spT (.lf 39511011 43465406) (.lf 44755836 49147299)) (.spT (.lf 39491719 43358913) (.lf 44733982 49038032))) (.spC (.spT (.lf 39472464 43252564) (.lf 44712171 48928914)) (.spT (.lf 39472464 43165235) (.lf 44712171 48841585)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39453209 43058799) (.lf 44690360 48732380)) (.spT (.lf 39453209 42949745) (.lf 44690360 48623326))) (.spC (.spT (.lf 39521197 42930703) (.lf 44668550 48514272)) (.spT (.lf 39521197 42843460) (.lf 44668550 48427029)))) (.spC (.spC (.spT (.lf 39521188 42756144) (.lf 44668539 48339711)) (.spT (.lf 39501900 42649868) (.lf 44646739 48230710))) (.spC (.spT (.lf 39501900 42562667) (.lf 44646739 48143510)) (.spT (.lf 39501900 42475467) (.lf 44646739 48056309))))) (.spC (.spC (.spC (.spT (.lf 39458318 42410521) (.lf 44646760 47947766)) (.spT (.lf 39458318 42323320) (.lf 44646760 47860565))) (.spC (.spT (.lf 39458318 42236119) (.lf 44646760 47773364)) (.spT (.lf 39501919 42192519) (.lf 44646760 47686163)))) (.spC (.spC (.spT (.lf 39501919 42105318) (.lf 44646760 47598963)) (.spT (.lf 39501919 42018118) (.lf 44646760 47511762))) (.spC (.spT (.lf 39501919 41952717) (.lf 44646760 47446361)) (.spT (.lf 39501919 41865516) (.lf 44646760 47359161))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B10_sub_105_p0 c4_B10_sub_105_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B10_sub_105_p2 c4_B10_sub_105_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B10_sub_105_p4 c4_B10_sub_105_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B10_sub_105_p6 c4_B10_sub_105_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16098796 17066575) (.lf 18733144 19847276)) (.spT (.lf 16098796 17048227) (.lf 18733144 19828928))) (.lf 29070281 30840462)) (.spT (.spC (.spT (.lf 16178198 17100918) (.lf 18740356 19809485)) (.spT (.lf 16170317 17074853) (.lf 18731227 19782100))) (.lf 29070281 30793725))) (.spC (.spT (.spC (.spT (.lf 16112834 17000448) (.lf 18749479 19783574)) (.spT (.lf 16186074 17055431) (.lf 18749479 19765317))) (.lf 29163747 30758683)) (.spT (.spC (.spT (.lf 16106657 17027309) (.lf 18742291 19736156)) (.spT (.lf 16106657 17008952) (.lf 18742291 19717799))) (.lf 29084475 30621098)))) (.spC (.spC (.spT (.spC (.spT (.lf 16106657 16992239) (.lf 18742291 19701086)) (.spT (.lf 16114544 16981734) (.lf 18751470 19691908))) (.lf 29084475 30586028)) (.spT (.spC (.spT (.lf 16114521 16971546) (.lf 18751443 19681716)) (.spT (.lf 16114521 16953180) (.lf 18751443 19663350))) (.lf 29098677 30553607))) (.spC (.spT (.spC (.spT (.lf 16122413 16941802) (.lf 18760626 19653299)) (.spT (.lf 16130304 16922109) (.lf 18769809 19634933))) (.lf 29098677 30506825)) (.spT (.spC (.spT (.lf 16128600 16912148) (.lf 18767825 19624686)) (.spT (.lf 16194020 16886045) (.lf 18758684 19597261))) (.lf 29112892 30474372))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16201915 16874435) (.lf 18767830 19586973)) (.spT (.lf 16209811 16863967) (.lf 18776976 19577827))) (.lf 29127086 30441949)) (.spT (.spC (.spT (.lf 16144324 16845816) (.lf 18786122 19560998)) (.spT (.lf 16144324 16827524) (.lf 18786122 19542706))) (.lf 29173914 30360000))) (.spC (.spT (.spC (.spT (.lf 16152199 16825043) (.lf 18795286 19541549)) (.spT (.lf 16152199 16806741) (.lf 18795286 19523248))) (.lf 29188146 30327517)) (.spT (.spC (.spT (.lf 16181973 16789490) (.lf 18787233 19504832)) (.spT (.lf 16153166 16778985) (.lf 18796411 19495654))) (.lf 29155531 30248120)))) (.spC (.spC (.spT (.spC (.spT (.lf 16189882 16796285) (.lf 18796416 19476243)) (.spT (.lf 16161061 16749064) (.lf 18805598 19467060))) (.lf 29169781 30215599)) (.spT (.spC (.spT (.lf 16198517 16767130) (.lf 18806441 19448517)) (.spT (.lf 16198517 16748710) (.lf 18806441 19430097))) (.lf 29184024 30183037))) (.spC (.spT (.spC (.spT (.lf 16169673 16709688) (.lf 18815620 19429133)) (.spT (.lf 16206422 16728009) (.lf 18815620 19410705))) (.lf 29198267 30150464)) (.spT (.spC (.spT (.lf 16212680 16707646) (.lf 18822885 19391378)) (.spT (.lf 16249444 16707646) (.lf 18822885 19391378))) (.lf 29212531 30117854)))))) = true) ∧
    (evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16220339 16687857) (.lf 18831777 19372856)) (.spT (.lf 16220339 16669502) (.lf 18831777 19354502))) (.lf 29226330 30086045)) (.spT (.spC (.spT (.lf 16236167 16668309) (.lf 18850153 19355928)) (.spT (.lf 16244076 16657818) (.lf 18859335 19346747))) (.lf 29240600 30065166))) (.spC (.spT (.spC (.spT (.lf 16236191 16639596) (.lf 18850180 19327219)) (.spT (.lf 16252015 16655456) (.lf 18868553 19308846))) (.lf 29348959 30032505)) (.spT (.spC (.spT (.lf 16244122 16612144) (.lf 18859389 19301080)) (.spT (.lf 16259955 16609523) (.lf 18877771 19301080))) (.lf 29363297 30011596)))) (.spC (.spC (.spT (.spC (.spT (.lf 16267894 16625556) (.lf 18886988 19281539)) (.spT (.lf 16267894 16607166) (.lf 18886988 19263149))) (.lf 29377634 29978894)) (.spT (.spC (.spT (.lf 16268864 16597720) (.lf 18888115 19253861)) (.spT (.lf 16276812 16587196) (.lf 18897342 19244634))) (.lf 29359212 29913461))) (.spC (.spT (.spC (.spT (.lf 16284756 16575636) (.lf 18906565 19234372)) (.spT (.lf 16284756 16566404) (.lf 18906565 19225140))) (.lf 29373540 29880710)) (.spT (.spC (.spT (.lf 16292711 16557389) (.lf 18915801 19217424)) (.spT (.lf 16300667 16546854) (.lf 18925037 19208188))) (.lf 29387890 29859727))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16300597 16530037) (.lf 18924956 19191359)) (.spT (.lf 16308556 16519497) (.lf 18934197 19182118))) (.lf 29402114 29791618)) (.spT (.spC (.spT (.lf 16316531 16524801) (.lf 18943456 19170225)) (.spT (.lf 16324498 16514259) (.lf 18952705 19160975))) (.lf 29430855 29761355))) (.spC (.spT (.spC (.spT (.lf 16324502 16485430) (.lf 18952710 19150655)) (.spT (.lf 16332477 16493387) (.lf 18961969 19141396))) (.lf 29459617 29742876)) (.spT (.spC (.spT (.lf 16340456 16484373) (.lf 18971232 19133676)) (.spT (.lf 16348434 16473816) (.lf 18980495 19124412))) (.lf 29474009 29721809)))) (.spC (.spC (.spT (.spC (.spT (.lf 16356390 16462266) (.lf 18989731 19114153)) (.spT (.lf 16356390 16452994) (.lf 18989731 19104880))) (.lf 29502750 29703338)) (.spT (.spC (.spT (.lf 16364376 16442395) (.lf 18999004 19095576)) (.spT (.lf 16372371 16450380) (.lf 19008285 19086294))) (.lf 29531575 29684831))) (.spC (.spT (.spC (.spT (.lf 16380365 16438793) (.lf 19017566 19075994)) (.spT (.lf 16388367 16428214) (.lf 19026857 19066704))) (.lf 29560429 29618857)) (.spT (.spC (.spT (.lf 16396373 16419197) (.lf 19036152 19058976)) (.spT (.lf 16404379 16408613) (.lf 19045447 19049681))) (.lf 29574869 29597694)))))) = true) ∧
    (evalC4Tree fn4_B10_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39830939 44679698) (.lf 45018632 50570808)) (.spT (.lf 39811490 44572666) (.lf 44996651 50460899))) (.spC (.spT (.lf 39792041 44531428) (.lf 44974669 50328944)) (.spT (.lf 39753182 44405328) (.lf 44930748 50197183)))) (.spC (.spC (.spT (.lf 39733790 44276520) (.lf 44908831 50065549)) (.spT (.lf 39714398 44169758) (.lf 44886913 49955962))) (.spC (.spT (.lf 39695025 44041268) (.lf 44865017 49824650)) (.spT (.lf 39675643 43934559) (.lf 44843111 49715116))))) (.spC (.spC (.spC (.spT (.lf 39549634 43809656) (.lf 44799585 49584603)) (.spT (.lf 39549634 43700282) (.lf 44799585 49475229))) (.spC (.spT (.lf 39530304 43593667) (.lf 44777689 49365791)) (.spT (.lf 39598425 43574630) (.lf 44755836 49256524)))) (.spC (.spC (.spT (.lf 39511011 43465406) (.lf 44755836 49147299)) (.spT (.lf 39491719 43358913) (.lf 44733982 49038032))) (.spC (.spT (.lf 39472464 43252564) (.lf 44712171 48928914)) (.spT (.lf 39472464 43165235) (.lf 44712171 48841585)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39453209 43058799) (.lf 44690360 48732380)) (.spT (.lf 39453209 42949745) (.lf 44690360 48623326))) (.spC (.spT (.lf 39521197 42930703) (.lf 44668550 48514272)) (.spT (.lf 39521197 42843460) (.lf 44668550 48427029)))) (.spC (.spC (.spT (.lf 39521188 42756144) (.lf 44668539 48339711)) (.spT (.lf 39501900 42649868) (.lf 44646739 48230710))) (.spC (.spT (.lf 39501900 42562667) (.lf 44646739 48143510)) (.spT (.lf 39501900 42475467) (.lf 44646739 48056309))))) (.spC (.spC (.spC (.spT (.lf 39458318 42410521) (.lf 44646760 47947766)) (.spT (.lf 39458318 42323320) (.lf 44646760 47860565))) (.spC (.spT (.lf 39458318 42236119) (.lf 44646760 47773364)) (.spT (.lf 39501919 42192519) (.lf 44646760 47686163)))) (.spC (.spC (.spT (.lf 39501919 42105318) (.lf 44646760 47598963)) (.spT (.lf 39501919 42018118) (.lf 44646760 47511762))) (.spC (.spT (.lf 39501919 41952717) (.lf 44646760 47446361)) (.spT (.lf 39501919 41865516) (.lf 44646760 47359161))))))) = true) :=
  ⟨c4_B10_sub_103, c4_B10_sub_104, c4_B10_sub_105⟩
