-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:59.221817+00:00
-- url     : https://prove2.me/submissions/da4097eb-ca52-47bc-b24f-58e8a249e681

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

private theorem c4_B2a_sub_55_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10582175 10582175) (.lf 11326803 12573141)) (.spT (.lf 10566502 10566502) (.lf 11310251 12556589))) (.lf 17589677 17589677)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_55_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10550898 10550898) (.lf 11299152 12539237)) (.spT (.lf 10535362 10535362) (.lf 11288139 12522718))) (.lf 17564856 17564856)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_55_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23201955 23201955) (.lf 24539790 27308298)) (.spT (.lf 23182244 23182244) (.lf 24539790 27284357))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_55_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10519893 10519893) (.lf 11271609 12506639)) (.spT (.lf 10504492 10504492) (.lf 11260618 12490152))) (.lf 17540296 17540296)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_55_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10489157 10489157) (.lf 11244045 12479651)) (.spT (.lf 10473889 10473889) (.lf 11233075 12457711))) (.lf 17515993 17515993)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_55_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23162786 23162786) (.lf 24519100 27274477)) (.spT (.lf 23143575 23143575) (.lf 24507116 27250509))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_55_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10458686 10458686) (.lf 11216497 12449197)) (.spT (.lf 10443549 10443549) (.lf 11205543 12427290))) (.lf 17491943 17491943)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_55_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10428478 10428478) (.lf 11189145 12411483)) (.spT (.lf 10413470 10413470) (.lf 11178212 12395085))) (.lf 17468144 17468144)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_55_p8 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23124610 23124610) (.lf 24495086 27230538)) (.spT (.lf 23105886 23105886) (.lf 24483125 27218578))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_55_p9 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10398528 10398528) (.lf 11167692 12380548)) (.spT (.lf 10383648 10383648) (.lf 11156828 12364253))) (.lf 17444592 17444592)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_55_p10 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10368833 10368833) (.lf 11140477 12352440)) (.spT (.lf 10354080 10354080) (.lf 11124206 12336168))) (.lf 17421284 17421284)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_55_p11 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23087401 23087401) (.lf 24471188 27208036)) (.spT (.lf 23069152 23069152) (.lf 24459251 27184161))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_55 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10582175 10582175) (.lf 11326803 12573141)) (.spT (.lf 10566502 10566502) (.lf 11310251 12556589))) (.lf 17589677 17589677)) (.spT (.spC (.spT (.lf 10550898 10550898) (.lf 11299152 12539237)) (.spT (.lf 10535362 10535362) (.lf 11288139 12522718))) (.lf 17564856 17564856))) (.spC (.spT (.lf 23201955 23201955) (.lf 24539790 27308298)) (.spT (.lf 23182244 23182244) (.lf 24539790 27284357)))) (.spT (.spC (.spT (.spC (.spT (.lf 10519893 10519893) (.lf 11271609 12506639)) (.spT (.lf 10504492 10504492) (.lf 11260618 12490152))) (.lf 17540296 17540296)) (.spT (.spC (.spT (.lf 10489157 10489157) (.lf 11244045 12479651)) (.spT (.lf 10473889 10473889) (.lf 11233075 12457711))) (.lf 17515993 17515993))) (.spC (.spT (.lf 23162786 23162786) (.lf 24519100 27274477)) (.spT (.lf 23143575 23143575) (.lf 24507116 27250509))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10458686 10458686) (.lf 11216497 12449197)) (.spT (.lf 10443549 10443549) (.lf 11205543 12427290))) (.lf 17491943 17491943)) (.spT (.spC (.spT (.lf 10428478 10428478) (.lf 11189145 12411483)) (.spT (.lf 10413470 10413470) (.lf 11178212 12395085))) (.lf 17468144 17468144))) (.spC (.spT (.lf 23124610 23124610) (.lf 24495086 27230538)) (.spT (.lf 23105886 23105886) (.lf 24483125 27218578)))) (.spT (.spC (.spT (.spC (.spT (.lf 10398528 10398528) (.lf 11167692 12380548)) (.spT (.lf 10383648 10383648) (.lf 11156828 12364253))) (.lf 17444592 17444592)) (.spT (.spC (.spT (.lf 10368833 10368833) (.lf 11140477 12352440)) (.spT (.lf 10354080 10354080) (.lf 11124206 12336168))) (.lf 17421284 17421284))) (.spC (.spT (.lf 23087401 23087401) (.lf 24471188 27208036)) (.spT (.lf 23069152 23069152) (.lf 24459251 27184161)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩) (by decide +kernel) c4_B2a_sub_55_p0 c4_B2a_sub_55_p1) c4_B2a_sub_55_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩) (by decide +kernel) c4_B2a_sub_55_p3 c4_B2a_sub_55_p4) c4_B2a_sub_55_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩) (by decide +kernel) c4_B2a_sub_55_p6 c4_B2a_sub_55_p7) c4_B2a_sub_55_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩) (by decide +kernel) c4_B2a_sub_55_p9 c4_B2a_sub_55_p10) c4_B2a_sub_55_p11)))

private theorem c4_B2a_sub_56_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10339390 10339390) (.lf 11112773 12319870)) (.spT (.lf 10324762 10324762) (.lf 11101952 12309049))) (.lf 17398217 17398217)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_56_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10310196 10310196) (.lf 11085737 12290530)) (.spT (.lf 10295692 10295692) (.lf 11080332 12274315))) (.lf 17375388 17375388)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_56_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23051136 23051136) (.lf 24448921 27163220)) (.spT (.lf 23033349 23033349) (.lf 24425057 27139356))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_56_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10281249 10281249) (.lf 11058733 12261045)) (.spT (.lf 10266866 10266866) (.lf 11047944 12244862))) (.lf 17352793 17352793)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_56_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10252544 10252544) (.lf 11042558 12233535)) (.spT (.lf 10238281 10238281) (.lf 11021011 12217375))) (.lf 17330431 17330431)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_56_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23015788 23015788) (.lf 24413160 27121365)) (.spT (.lf 22998452 22998452) (.lf 24401245 27109451))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_56_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10224078 10224078) (.lf 11015614 12198604)) (.spT (.lf 10209935 10209935) (.lf 11004856 12187847))) (.lf 17308297 17308297)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_56_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10195850 10195850) (.lf 10988848 12172434)) (.spT (.lf 10181824 10181824) (.lf 10978159 12161744))) (.lf 17286390 17286390)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_56_p8 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22981336 22981336) (.lf 24390767 27088464)) (.spT (.lf 22964438 22964438) (.lf 24378858 27076555))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_56_p9 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10167856 10167856) (.lf 10967407 12144735)) (.spT (.lf 10153945 10153945) (.lf 10951404 12128732))) (.lf 17264706 17264706)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_56_p10 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10140093 10140093) (.lf 10935317 12118542)) (.spT (.lf 10126297 10126297) (.lf 10924669 12102570))) (.lf 17243242 17243242)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_56_p11 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22947756 22947756) (.lf 24366948 27051549)) (.spT (.lf 22931286 22931286) (.lf 24355062 27039662))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_56 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10339390 10339390) (.lf 11112773 12319870)) (.spT (.lf 10324762 10324762) (.lf 11101952 12309049))) (.lf 17398217 17398217)) (.spT (.spC (.spT (.lf 10310196 10310196) (.lf 11085737 12290530)) (.spT (.lf 10295692 10295692) (.lf 11080332 12274315))) (.lf 17375388 17375388))) (.spC (.spT (.lf 23051136 23051136) (.lf 24448921 27163220)) (.spT (.lf 23033349 23033349) (.lf 24425057 27139356)))) (.spT (.spC (.spT (.spC (.spT (.lf 10281249 10281249) (.lf 11058733 12261045)) (.spT (.lf 10266866 10266866) (.lf 11047944 12244862))) (.lf 17352793 17352793)) (.spT (.spC (.spT (.lf 10252544 10252544) (.lf 11042558 12233535)) (.spT (.lf 10238281 10238281) (.lf 11021011 12217375))) (.lf 17330431 17330431))) (.spC (.spT (.lf 23015788 23015788) (.lf 24413160 27121365)) (.spT (.lf 22998452 22998452) (.lf 24401245 27109451))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10224078 10224078) (.lf 11015614 12198604)) (.spT (.lf 10209935 10209935) (.lf 11004856 12187847))) (.lf 17308297 17308297)) (.spT (.spC (.spT (.lf 10195850 10195850) (.lf 10988848 12172434)) (.spT (.lf 10181824 10181824) (.lf 10978159 12161744))) (.lf 17286390 17286390))) (.spC (.spT (.lf 22981336 22981336) (.lf 24390767 27088464)) (.spT (.lf 22964438 22964438) (.lf 24378858 27076555)))) (.spT (.spC (.spT (.spC (.spT (.lf 10167856 10167856) (.lf 10967407 12144735)) (.spT (.lf 10153945 10153945) (.lf 10951404 12128732))) (.lf 17264706 17264706)) (.spT (.spC (.spT (.lf 10140093 10140093) (.lf 10935317 12118542)) (.spT (.lf 10126297 10126297) (.lf 10924669 12102570))) (.lf 17243242 17243242))) (.spC (.spT (.lf 22947756 22947756) (.lf 24366948 27051549)) (.spT (.lf 22931286 22931286) (.lf 24355062 27039662)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩) (by decide +kernel) c4_B2a_sub_56_p0 c4_B2a_sub_56_p1) c4_B2a_sub_56_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩) (by decide +kernel) c4_B2a_sub_56_p3 c4_B2a_sub_56_p4) c4_B2a_sub_56_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩) (by decide +kernel) c4_B2a_sub_56_p6 c4_B2a_sub_56_p7) c4_B2a_sub_56_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩) (by decide +kernel) c4_B2a_sub_56_p9 c4_B2a_sub_56_p10) c4_B2a_sub_56_p11)))

private theorem c4_B2a_sub_57_p0 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10112558 10112558) (.lf 10918552 12086211)) (.spT (.lf 10098875 10098875) (.lf 10907921 12075579))) (.lf 17221996 17221996)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_57_p1 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10085248 10085248) (.lf 10891989 12057476)) (.spT (.lf 10071677 10071677) (.lf 10881373 12046860))) (.lf 17200966 17200966)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_57_p2 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22915026 22915026) (.lf 24346171 27018949)) (.spT (.lf 22898974 22898974) (.lf 24346171 27007050))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_57_p3 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10058162 10058162) (.lf 10865441 12029605)) (.spT (.lf 10044701 10044701) (.lf 10854841 12019004))) (.lf 17180148 17180148)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_57_p4 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10031295 10031295) (.lf 10844256 12007536)) (.spT (.lf 10017944 10017944) (.lf 10828379 11986367))) (.lf 17159539 17159539)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_57_p5 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22883126 22883126) (.lf 24322407 26985046)) (.spT (.lf 22867481 22867481) (.lf 24310525 26973164))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_57_p6 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10004646 10004646) (.lf 10816306 11975646)) (.spT (.lf 9991403 9991403) (.lf 10805785 11965125))) (.lf 17139139 17139139)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_57_p7 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9978212 9978212) (.lf 10795304 11955208)) (.spT (.lf 9965075 9965075) (.lf 10779552 11934205))) (.lf 17118943 17118943)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_57_p8 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22852035 22852035) (.lf 24298690 26953837)) (.spT (.lf 22836787 22836787) (.lf 24286825 26941972))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_57_p9 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9951991 9951991) (.lf 10774240 11930622)) (.spT (.lf 9938959 9938959) (.lf 10758518 11914901))) (.lf 17098949 17098949)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_57_p10 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9925979 9925979) (.lf 10742820 11899632)) (.spT (.lf 9913051 9913051) (.lf 10732355 11889167))) (.lf 17079155 17079155)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_57_p11 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22821734 22821734) (.lf 24286802 26928908)) (.spT (.lf 22806873 22806873) (.lf 24274961 26917067))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_57 :
    evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10112558 10112558) (.lf 10918552 12086211)) (.spT (.lf 10098875 10098875) (.lf 10907921 12075579))) (.lf 17221996 17221996)) (.spT (.spC (.spT (.lf 10085248 10085248) (.lf 10891989 12057476)) (.spT (.lf 10071677 10071677) (.lf 10881373 12046860))) (.lf 17200966 17200966))) (.spC (.spT (.lf 22915026 22915026) (.lf 24346171 27018949)) (.spT (.lf 22898974 22898974) (.lf 24346171 27007050)))) (.spT (.spC (.spT (.spC (.spT (.lf 10058162 10058162) (.lf 10865441 12029605)) (.spT (.lf 10044701 10044701) (.lf 10854841 12019004))) (.lf 17180148 17180148)) (.spT (.spC (.spT (.lf 10031295 10031295) (.lf 10844256 12007536)) (.spT (.lf 10017944 10017944) (.lf 10828379 11986367))) (.lf 17159539 17159539))) (.spC (.spT (.lf 22883126 22883126) (.lf 24322407 26985046)) (.spT (.lf 22867481 22867481) (.lf 24310525 26973164))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10004646 10004646) (.lf 10816306 11975646)) (.spT (.lf 9991403 9991403) (.lf 10805785 11965125))) (.lf 17139139 17139139)) (.spT (.spC (.spT (.lf 9978212 9978212) (.lf 10795304 11955208)) (.spT (.lf 9965075 9965075) (.lf 10779552 11934205))) (.lf 17118943 17118943))) (.spC (.spT (.lf 22852035 22852035) (.lf 24298690 26953837)) (.spT (.lf 22836787 22836787) (.lf 24286825 26941972)))) (.spT (.spC (.spT (.spC (.spT (.lf 9951991 9951991) (.lf 10774240 11930622)) (.spT (.lf 9938959 9938959) (.lf 10758518 11914901))) (.lf 17098949 17098949)) (.spT (.spC (.spT (.lf 9925979 9925979) (.lf 10742820 11899632)) (.spT (.lf 9913051 9913051) (.lf 10732355 11889167))) (.lf 17079155 17079155))) (.spC (.spT (.lf 22821734 22821734) (.lf 24286802 26928908)) (.spT (.lf 22806873 22806873) (.lf 24274961 26917067)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩) (by decide +kernel) c4_B2a_sub_57_p0 c4_B2a_sub_57_p1) c4_B2a_sub_57_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩) (by decide +kernel) c4_B2a_sub_57_p3 c4_B2a_sub_57_p4) c4_B2a_sub_57_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩) (by decide +kernel) c4_B2a_sub_57_p6 c4_B2a_sub_57_p7) c4_B2a_sub_57_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩) (by decide +kernel) c4_B2a_sub_57_p9 c4_B2a_sub_57_p10) c4_B2a_sub_57_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10582175 10582175) (.lf 11326803 12573141)) (.spT (.lf 10566502 10566502) (.lf 11310251 12556589))) (.lf 17589677 17589677)) (.spT (.spC (.spT (.lf 10550898 10550898) (.lf 11299152 12539237)) (.spT (.lf 10535362 10535362) (.lf 11288139 12522718))) (.lf 17564856 17564856))) (.spC (.spT (.lf 23201955 23201955) (.lf 24539790 27308298)) (.spT (.lf 23182244 23182244) (.lf 24539790 27284357)))) (.spT (.spC (.spT (.spC (.spT (.lf 10519893 10519893) (.lf 11271609 12506639)) (.spT (.lf 10504492 10504492) (.lf 11260618 12490152))) (.lf 17540296 17540296)) (.spT (.spC (.spT (.lf 10489157 10489157) (.lf 11244045 12479651)) (.spT (.lf 10473889 10473889) (.lf 11233075 12457711))) (.lf 17515993 17515993))) (.spC (.spT (.lf 23162786 23162786) (.lf 24519100 27274477)) (.spT (.lf 23143575 23143575) (.lf 24507116 27250509))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10458686 10458686) (.lf 11216497 12449197)) (.spT (.lf 10443549 10443549) (.lf 11205543 12427290))) (.lf 17491943 17491943)) (.spT (.spC (.spT (.lf 10428478 10428478) (.lf 11189145 12411483)) (.spT (.lf 10413470 10413470) (.lf 11178212 12395085))) (.lf 17468144 17468144))) (.spC (.spT (.lf 23124610 23124610) (.lf 24495086 27230538)) (.spT (.lf 23105886 23105886) (.lf 24483125 27218578)))) (.spT (.spC (.spT (.spC (.spT (.lf 10398528 10398528) (.lf 11167692 12380548)) (.spT (.lf 10383648 10383648) (.lf 11156828 12364253))) (.lf 17444592 17444592)) (.spT (.spC (.spT (.lf 10368833 10368833) (.lf 11140477 12352440)) (.spT (.lf 10354080 10354080) (.lf 11124206 12336168))) (.lf 17421284 17421284))) (.spC (.spT (.lf 23087401 23087401) (.lf 24471188 27208036)) (.spT (.lf 23069152 23069152) (.lf 24459251 27184161)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10339390 10339390) (.lf 11112773 12319870)) (.spT (.lf 10324762 10324762) (.lf 11101952 12309049))) (.lf 17398217 17398217)) (.spT (.spC (.spT (.lf 10310196 10310196) (.lf 11085737 12290530)) (.spT (.lf 10295692 10295692) (.lf 11080332 12274315))) (.lf 17375388 17375388))) (.spC (.spT (.lf 23051136 23051136) (.lf 24448921 27163220)) (.spT (.lf 23033349 23033349) (.lf 24425057 27139356)))) (.spT (.spC (.spT (.spC (.spT (.lf 10281249 10281249) (.lf 11058733 12261045)) (.spT (.lf 10266866 10266866) (.lf 11047944 12244862))) (.lf 17352793 17352793)) (.spT (.spC (.spT (.lf 10252544 10252544) (.lf 11042558 12233535)) (.spT (.lf 10238281 10238281) (.lf 11021011 12217375))) (.lf 17330431 17330431))) (.spC (.spT (.lf 23015788 23015788) (.lf 24413160 27121365)) (.spT (.lf 22998452 22998452) (.lf 24401245 27109451))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10224078 10224078) (.lf 11015614 12198604)) (.spT (.lf 10209935 10209935) (.lf 11004856 12187847))) (.lf 17308297 17308297)) (.spT (.spC (.spT (.lf 10195850 10195850) (.lf 10988848 12172434)) (.spT (.lf 10181824 10181824) (.lf 10978159 12161744))) (.lf 17286390 17286390))) (.spC (.spT (.lf 22981336 22981336) (.lf 24390767 27088464)) (.spT (.lf 22964438 22964438) (.lf 24378858 27076555)))) (.spT (.spC (.spT (.spC (.spT (.lf 10167856 10167856) (.lf 10967407 12144735)) (.spT (.lf 10153945 10153945) (.lf 10951404 12128732))) (.lf 17264706 17264706)) (.spT (.spC (.spT (.lf 10140093 10140093) (.lf 10935317 12118542)) (.spT (.lf 10126297 10126297) (.lf 10924669 12102570))) (.lf 17243242 17243242))) (.spC (.spT (.lf 22947756 22947756) (.lf 24366948 27051549)) (.spT (.lf 22931286 22931286) (.lf 24355062 27039662)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10112558 10112558) (.lf 10918552 12086211)) (.spT (.lf 10098875 10098875) (.lf 10907921 12075579))) (.lf 17221996 17221996)) (.spT (.spC (.spT (.lf 10085248 10085248) (.lf 10891989 12057476)) (.spT (.lf 10071677 10071677) (.lf 10881373 12046860))) (.lf 17200966 17200966))) (.spC (.spT (.lf 22915026 22915026) (.lf 24346171 27018949)) (.spT (.lf 22898974 22898974) (.lf 24346171 27007050)))) (.spT (.spC (.spT (.spC (.spT (.lf 10058162 10058162) (.lf 10865441 12029605)) (.spT (.lf 10044701 10044701) (.lf 10854841 12019004))) (.lf 17180148 17180148)) (.spT (.spC (.spT (.lf 10031295 10031295) (.lf 10844256 12007536)) (.spT (.lf 10017944 10017944) (.lf 10828379 11986367))) (.lf 17159539 17159539))) (.spC (.spT (.lf 22883126 22883126) (.lf 24322407 26985046)) (.spT (.lf 22867481 22867481) (.lf 24310525 26973164))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10004646 10004646) (.lf 10816306 11975646)) (.spT (.lf 9991403 9991403) (.lf 10805785 11965125))) (.lf 17139139 17139139)) (.spT (.spC (.spT (.lf 9978212 9978212) (.lf 10795304 11955208)) (.spT (.lf 9965075 9965075) (.lf 10779552 11934205))) (.lf 17118943 17118943))) (.spC (.spT (.lf 22852035 22852035) (.lf 24298690 26953837)) (.spT (.lf 22836787 22836787) (.lf 24286825 26941972)))) (.spT (.spC (.spT (.spC (.spT (.lf 9951991 9951991) (.lf 10774240 11930622)) (.spT (.lf 9938959 9938959) (.lf 10758518 11914901))) (.lf 17098949 17098949)) (.spT (.spC (.spT (.lf 9925979 9925979) (.lf 10742820 11899632)) (.spT (.lf 9913051 9913051) (.lf 10732355 11889167))) (.lf 17079155 17079155))) (.spC (.spT (.lf 22821734 22821734) (.lf 24286802 26928908)) (.spT (.lf 22806873 22806873) (.lf 24274961 26917067)))))) = true) :=
  ⟨c4_B2a_sub_55, c4_B2a_sub_56, c4_B2a_sub_57⟩
