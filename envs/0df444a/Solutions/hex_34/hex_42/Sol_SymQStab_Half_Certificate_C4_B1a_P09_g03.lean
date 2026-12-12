-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P09_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:33:34.585925+00:00
-- url     : https://prove2.me/submissions/d69ddcab-ebb8-46b9-a583-4968a0fab4df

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

private theorem c4_B1a_sub_177_p0 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16412682 16412682) (.lf 21692233 21692233)) (.spT (.lf 16404716 16404716) (.lf 21681704 21681704))) (.spC (.spT (.lf 26971783 26971783) (.lf 29401995 29686764)) (.spT (.lf 26958692 26958692) (.lf 29387639 29658051)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_177_p1 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16396860 16396860) (.lf 21671321 21671321)) (.spT (.lf 16389113 16389113) (.lf 21661082 21661082))) (.spC (.spT (.lf 26945781 26945781) (.lf 29373296 29643663)) (.spT (.lf 26933050 26933050) (.lf 29358954 29629320)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_177_p2 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16381475 16381475) (.lf 21650987 21650987)) (.spT (.lf 16373946 16373946) (.lf 21641035 21641035))) (.spC (.spT (.lf 26920499 26920499) (.lf 29358982 29617527)) (.spT (.lf 26908125 26908125) (.lf 29344654 29603198)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_177_p3 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16366525 16366525) (.lf 21631227 21631227)) (.spT (.lf 16359212 16359212) (.lf 21621562 21621562))) (.spC (.spT (.lf 26895930 26895930) (.lf 29330325 29588824)) (.spT (.lf 26883912 26883912) (.lf 29316011 29574509)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_177_p4 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16352006 16352006) (.lf 21612038 21612038)) (.spT (.lf 16344908 16344908) (.lf 21602657 21602657))) (.spC (.spT (.lf 26872071 26872071) (.lf 29315990 29562696)) (.spT (.lf 26860406 26860406) (.lf 29301682 29548388)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_177_p5 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16337917 16337917) (.lf 21593417 21593417)) (.spT (.lf 16331032 16331032) (.lf 21584318 21584318))) (.spC (.spT (.lf 26848917 26848917) (.lf 29287375 29534035)) (.spT (.lf 26837603 26837603) (.lf 29273081 29519741)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_177_p6 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16324254 16324254) (.lf 21575359 21575359)) (.spT (.lf 16317582 16317582) (.lf 21566541 21566541))) (.spC (.spT (.lf 26826465 26826465) (.lf 29258781 29493671)) (.spT (.lf 26815500 26815500) (.lf 29258781 29493671)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_177_p7 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16311016 16311016) (.lf 21557863 21557863)) (.spT (.lf 16304555 16304555) (.lf 21549324 21549324))) (.spC (.spT (.lf 26804710 26804710) (.lf 29244494 29479339)) (.spT (.lf 26794092 26794092) (.lf 29230222 29465066)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_177 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16412682 16412682) (.lf 21692233 21692233)) (.spT (.lf 16404716 16404716) (.lf 21681704 21681704))) (.spC (.spT (.lf 26971783 26971783) (.lf 29401995 29686764)) (.spT (.lf 26958692 26958692) (.lf 29387639 29658051)))) (.spT (.spC (.spT (.lf 16396860 16396860) (.lf 21671321 21671321)) (.spT (.lf 16389113 16389113) (.lf 21661082 21661082))) (.spC (.spT (.lf 26945781 26945781) (.lf 29373296 29643663)) (.spT (.lf 26933050 26933050) (.lf 29358954 29629320))))) (.spC (.spT (.spC (.spT (.lf 16381475 16381475) (.lf 21650987 21650987)) (.spT (.lf 16373946 16373946) (.lf 21641035 21641035))) (.spC (.spT (.lf 26920499 26920499) (.lf 29358982 29617527)) (.spT (.lf 26908125 26908125) (.lf 29344654 29603198)))) (.spT (.spC (.spT (.lf 16366525 16366525) (.lf 21631227 21631227)) (.spT (.lf 16359212 16359212) (.lf 21621562 21621562))) (.spC (.spT (.lf 26895930 26895930) (.lf 29330325 29588824)) (.spT (.lf 26883912 26883912) (.lf 29316011 29574509)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16352006 16352006) (.lf 21612038 21612038)) (.spT (.lf 16344908 16344908) (.lf 21602657 21602657))) (.spC (.spT (.lf 26872071 26872071) (.lf 29315990 29562696)) (.spT (.lf 26860406 26860406) (.lf 29301682 29548388)))) (.spT (.spC (.spT (.lf 16337917 16337917) (.lf 21593417 21593417)) (.spT (.lf 16331032 16331032) (.lf 21584318 21584318))) (.spC (.spT (.lf 26848917 26848917) (.lf 29287375 29534035)) (.spT (.lf 26837603 26837603) (.lf 29273081 29519741))))) (.spC (.spT (.spC (.spT (.lf 16324254 16324254) (.lf 21575359 21575359)) (.spT (.lf 16317582 16317582) (.lf 21566541 21566541))) (.spC (.spT (.lf 26826465 26826465) (.lf 29258781 29493671)) (.spT (.lf 26815500 26815500) (.lf 29258781 29493671)))) (.spT (.spC (.spT (.lf 16311016 16311016) (.lf 21557863 21557863)) (.spT (.lf 16304555 16304555) (.lf 21549324 21549324))) (.spC (.spT (.lf 26804710 26804710) (.lf 29244494 29479339)) (.spT (.lf 26794092 26794092) (.lf 29230222 29465066))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B1a_sub_177_p0 c4_B1a_sub_177_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B1a_sub_177_p2 c4_B1a_sub_177_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B1a_sub_177_p4 c4_B1a_sub_177_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B1a_sub_177_p6 c4_B1a_sub_177_p7)))

private theorem c4_B1a_sub_178_p0 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16298200 16298200) (.lf 21540924 21540924)) (.spT (.lf 16291949 16291949) (.lf 21532663 21532663))) (.spC (.spT (.lf 26783648 26783648) (.lf 29218565 29441941)) (.spT (.lf 26773376 26773376) (.lf 29218565 29427674)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_178_p1 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16285804 16285804) (.lf 21524540 21524540)) (.spT (.lf 16279762 16279762) (.lf 21516555 21516555))) (.spC (.spT (.lf 26763277 26763277) (.lf 29204306 29415939)) (.spT (.lf 26753348 26753348) (.lf 29190046 29401679)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_178_p2 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16273825 16273825) (.lf 21508708 21508708)) (.spT (.lf 16267991 16267991) (.lf 21500998 21500998))) (.spC (.spT (.lf 26743591 26743591) (.lf 29190060 29401681)) (.spT (.lf 26734005 26734005) (.lf 29175807 29387429)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_178_p3 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16262262 16262262) (.lf 21493425 21493425)) (.spT (.lf 16256635 16256635) (.lf 21485989 21485989))) (.spC (.spT (.lf 26724589 26724589) (.lf 29175807 29373144)) (.spT (.lf 26715343 26715343) (.lf 29161568 29358905)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_178_p4 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16251112 16251112) (.lf 21478689 21478689)) (.spT (.lf 16245691 16245691) (.lf 21471525 21471525))) (.spC (.spT (.lf 26706266 26706266) (.lf 29161574 29347205)) (.spT (.lf 26697358 26697358) (.lf 29147342 29332973)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_178_p5 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16240374 16240374) (.lf 21464497 21464497)) (.spT (.lf 16235158 16235158) (.lf 21457604 21457604))) (.spC (.spT (.lf 26688619 26688619) (.lf 29133110 29318725)) (.spT (.lf 26680049 26680049) (.lf 29133110 29318725)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_178_p6 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16230045 16230045) (.lf 21450846 21450846)) (.spT (.lf 16225034 16225034) (.lf 21444223 21444223))) (.spC (.spT (.lf 26671646 26671646) (.lf 29118878 29307005)) (.spT (.lf 26663411 26663411) (.lf 29118878 29292786)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_178_p7 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16220125 16220125) (.lf 21437734 21437734)) (.spT (.lf 16215317 16215317) (.lf 21431380 21431380))) (.spC (.spT (.lf 26655343 26655343) (.lf 29104667 29278559)) (.spT (.lf 26647442 26647442) (.lf 29104667 29264348)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_178 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16298200 16298200) (.lf 21540924 21540924)) (.spT (.lf 16291949 16291949) (.lf 21532663 21532663))) (.spC (.spT (.lf 26783648 26783648) (.lf 29218565 29441941)) (.spT (.lf 26773376 26773376) (.lf 29218565 29427674)))) (.spT (.spC (.spT (.lf 16285804 16285804) (.lf 21524540 21524540)) (.spT (.lf 16279762 16279762) (.lf 21516555 21516555))) (.spC (.spT (.lf 26763277 26763277) (.lf 29204306 29415939)) (.spT (.lf 26753348 26753348) (.lf 29190046 29401679))))) (.spC (.spT (.spC (.spT (.lf 16273825 16273825) (.lf 21508708 21508708)) (.spT (.lf 16267991 16267991) (.lf 21500998 21500998))) (.spC (.spT (.lf 26743591 26743591) (.lf 29190060 29401681)) (.spT (.lf 26734005 26734005) (.lf 29175807 29387429)))) (.spT (.spC (.spT (.lf 16262262 16262262) (.lf 21493425 21493425)) (.spT (.lf 16256635 16256635) (.lf 21485989 21485989))) (.spC (.spT (.lf 26724589 26724589) (.lf 29175807 29373144)) (.spT (.lf 26715343 26715343) (.lf 29161568 29358905)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16251112 16251112) (.lf 21478689 21478689)) (.spT (.lf 16245691 16245691) (.lf 21471525 21471525))) (.spC (.spT (.lf 26706266 26706266) (.lf 29161574 29347205)) (.spT (.lf 26697358 26697358) (.lf 29147342 29332973)))) (.spT (.spC (.spT (.lf 16240374 16240374) (.lf 21464497 21464497)) (.spT (.lf 16235158 16235158) (.lf 21457604 21457604))) (.spC (.spT (.lf 26688619 26688619) (.lf 29133110 29318725)) (.spT (.lf 26680049 26680049) (.lf 29133110 29318725))))) (.spC (.spT (.spC (.spT (.lf 16230045 16230045) (.lf 21450846 21450846)) (.spT (.lf 16225034 16225034) (.lf 21444223 21444223))) (.spC (.spT (.lf 26671646 26671646) (.lf 29118878 29307005)) (.spT (.lf 26663411 26663411) (.lf 29118878 29292786)))) (.spT (.spC (.spT (.lf 16220125 16220125) (.lf 21437734 21437734)) (.spT (.lf 16215317 16215317) (.lf 21431380 21431380))) (.spC (.spT (.lf 26655343 26655343) (.lf 29104667 29278559)) (.spT (.lf 26647442 26647442) (.lf 29104667 29264348))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B1a_sub_178_p0 c4_B1a_sub_178_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B1a_sub_178_p2 c4_B1a_sub_178_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B1a_sub_178_p4 c4_B1a_sub_178_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B1a_sub_178_p6 c4_B1a_sub_178_p7)))

private theorem c4_B1a_sub_179_p0 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16210610 16210610) (.lf 21425159 21425159)) (.spT (.lf 16206005 16206005) (.lf 21419072 21419072))) (.spC (.spT (.lf 26639708 26639708) (.lf 29090337 29252540)) (.spT (.lf 26632140 26632140) (.lf 29090337 29252540)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_179_p1 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16201500 16201500) (.lf 21413119 21413119)) (.spT (.lf 16197097 16197097) (.lf 21407299 21407299))) (.spC (.spT (.lf 26624737 26624737) (.lf 29076133 29238320)) (.spT (.lf 26617500 26617500) (.lf 29076133 29224123)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_179_p2 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16192794 16192794) (.lf 21401611 21401611)) (.spT (.lf 16188591 16188591) (.lf 21396057 21396057))) (.spC (.spT (.lf 26610429 26610429) (.lf 29076147 29226656)) (.spT (.lf 26603522 26603522) (.lf 29061957 29212466)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_179_p3 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16184488 16184488) (.lf 21390634 21390634)) (.spT (.lf 16180486 16180486) (.lf 21385344 21385344))) (.spC (.spT (.lf 26596780 26596780) (.lf 29061950 29198259)) (.spT (.lf 26590203 26590203) (.lf 29061950 29198259)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_179_p4 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16176583 16176583) (.lf 21380186 21380186)) (.spT (.lf 16172780 16172780) (.lf 21375160 21375160))) (.spC (.spT (.lf 26583789 26583789) (.lf 29047780 29186634)) (.spT (.lf 26577540 26577540) (.lf 29047780 29172450)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_179_p5 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16169077 16169077) (.lf 21370265 21370265)) (.spT (.lf 16165473 16165473) (.lf 21365502 21365502))) (.spC (.spT (.lf 26571454 26571454) (.lf 29033604 29168368)) (.spT (.lf 26565531 26565531) (.lf 29033604 29154192)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_179_p6 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16161968 16161968) (.lf 21360869 21360869)) (.spT (.lf 16158562 16158562) (.lf 21356368 21356368))) (.spC (.spT (.lf 26559771 26559771) (.lf 29033597 29154172)) (.spT (.lf 26554174 26554174) (.lf 29019427 29140003)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_179_p7 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16155255 16155255) (.lf 21351997 21351997)) (.spT (.lf 16152047 16152047) (.lf 21347757 21347757))) (.spC (.spT (.lf 26548739 26548739) (.lf 29019427 29142527)) (.spT (.lf 26543467 26543467) (.lf 29019427 29128358)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_179 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16210610 16210610) (.lf 21425159 21425159)) (.spT (.lf 16206005 16206005) (.lf 21419072 21419072))) (.spC (.spT (.lf 26639708 26639708) (.lf 29090337 29252540)) (.spT (.lf 26632140 26632140) (.lf 29090337 29252540)))) (.spT (.spC (.spT (.lf 16201500 16201500) (.lf 21413119 21413119)) (.spT (.lf 16197097 16197097) (.lf 21407299 21407299))) (.spC (.spT (.lf 26624737 26624737) (.lf 29076133 29238320)) (.spT (.lf 26617500 26617500) (.lf 29076133 29224123))))) (.spC (.spT (.spC (.spT (.lf 16192794 16192794) (.lf 21401611 21401611)) (.spT (.lf 16188591 16188591) (.lf 21396057 21396057))) (.spC (.spT (.lf 26610429 26610429) (.lf 29076147 29226656)) (.spT (.lf 26603522 26603522) (.lf 29061957 29212466)))) (.spT (.spC (.spT (.lf 16184488 16184488) (.lf 21390634 21390634)) (.spT (.lf 16180486 16180486) (.lf 21385344 21385344))) (.spC (.spT (.lf 26596780 26596780) (.lf 29061950 29198259)) (.spT (.lf 26590203 26590203) (.lf 29061950 29198259)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16176583 16176583) (.lf 21380186 21380186)) (.spT (.lf 16172780 16172780) (.lf 21375160 21375160))) (.spC (.spT (.lf 26583789 26583789) (.lf 29047780 29186634)) (.spT (.lf 26577540 26577540) (.lf 29047780 29172450)))) (.spT (.spC (.spT (.lf 16169077 16169077) (.lf 21370265 21370265)) (.spT (.lf 16165473 16165473) (.lf 21365502 21365502))) (.spC (.spT (.lf 26571454 26571454) (.lf 29033604 29168368)) (.spT (.lf 26565531 26565531) (.lf 29033604 29154192))))) (.spC (.spT (.spC (.spT (.lf 16161968 16161968) (.lf 21360869 21360869)) (.spT (.lf 16158562 16158562) (.lf 21356368 21356368))) (.spC (.spT (.lf 26559771 26559771) (.lf 29033597 29154172)) (.spT (.lf 26554174 26554174) (.lf 29019427 29140003)))) (.spT (.spC (.spT (.lf 16155255 16155255) (.lf 21351997 21351997)) (.spT (.lf 16152047 16152047) (.lf 21347757 21347757))) (.spC (.spT (.lf 26548739 26548739) (.lf 29019427 29142527)) (.spT (.lf 26543467 26543467) (.lf 29019427 29128358))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B1a_sub_179_p0 c4_B1a_sub_179_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B1a_sub_179_p2 c4_B1a_sub_179_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B1a_sub_179_p4 c4_B1a_sub_179_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B1a_sub_179_p6 c4_B1a_sub_179_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16412682 16412682) (.lf 21692233 21692233)) (.spT (.lf 16404716 16404716) (.lf 21681704 21681704))) (.spC (.spT (.lf 26971783 26971783) (.lf 29401995 29686764)) (.spT (.lf 26958692 26958692) (.lf 29387639 29658051)))) (.spT (.spC (.spT (.lf 16396860 16396860) (.lf 21671321 21671321)) (.spT (.lf 16389113 16389113) (.lf 21661082 21661082))) (.spC (.spT (.lf 26945781 26945781) (.lf 29373296 29643663)) (.spT (.lf 26933050 26933050) (.lf 29358954 29629320))))) (.spC (.spT (.spC (.spT (.lf 16381475 16381475) (.lf 21650987 21650987)) (.spT (.lf 16373946 16373946) (.lf 21641035 21641035))) (.spC (.spT (.lf 26920499 26920499) (.lf 29358982 29617527)) (.spT (.lf 26908125 26908125) (.lf 29344654 29603198)))) (.spT (.spC (.spT (.lf 16366525 16366525) (.lf 21631227 21631227)) (.spT (.lf 16359212 16359212) (.lf 21621562 21621562))) (.spC (.spT (.lf 26895930 26895930) (.lf 29330325 29588824)) (.spT (.lf 26883912 26883912) (.lf 29316011 29574509)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16352006 16352006) (.lf 21612038 21612038)) (.spT (.lf 16344908 16344908) (.lf 21602657 21602657))) (.spC (.spT (.lf 26872071 26872071) (.lf 29315990 29562696)) (.spT (.lf 26860406 26860406) (.lf 29301682 29548388)))) (.spT (.spC (.spT (.lf 16337917 16337917) (.lf 21593417 21593417)) (.spT (.lf 16331032 16331032) (.lf 21584318 21584318))) (.spC (.spT (.lf 26848917 26848917) (.lf 29287375 29534035)) (.spT (.lf 26837603 26837603) (.lf 29273081 29519741))))) (.spC (.spT (.spC (.spT (.lf 16324254 16324254) (.lf 21575359 21575359)) (.spT (.lf 16317582 16317582) (.lf 21566541 21566541))) (.spC (.spT (.lf 26826465 26826465) (.lf 29258781 29493671)) (.spT (.lf 26815500 26815500) (.lf 29258781 29493671)))) (.spT (.spC (.spT (.lf 16311016 16311016) (.lf 21557863 21557863)) (.spT (.lf 16304555 16304555) (.lf 21549324 21549324))) (.spC (.spT (.lf 26804710 26804710) (.lf 29244494 29479339)) (.spT (.lf 26794092 26794092) (.lf 29230222 29465066))))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16298200 16298200) (.lf 21540924 21540924)) (.spT (.lf 16291949 16291949) (.lf 21532663 21532663))) (.spC (.spT (.lf 26783648 26783648) (.lf 29218565 29441941)) (.spT (.lf 26773376 26773376) (.lf 29218565 29427674)))) (.spT (.spC (.spT (.lf 16285804 16285804) (.lf 21524540 21524540)) (.spT (.lf 16279762 16279762) (.lf 21516555 21516555))) (.spC (.spT (.lf 26763277 26763277) (.lf 29204306 29415939)) (.spT (.lf 26753348 26753348) (.lf 29190046 29401679))))) (.spC (.spT (.spC (.spT (.lf 16273825 16273825) (.lf 21508708 21508708)) (.spT (.lf 16267991 16267991) (.lf 21500998 21500998))) (.spC (.spT (.lf 26743591 26743591) (.lf 29190060 29401681)) (.spT (.lf 26734005 26734005) (.lf 29175807 29387429)))) (.spT (.spC (.spT (.lf 16262262 16262262) (.lf 21493425 21493425)) (.spT (.lf 16256635 16256635) (.lf 21485989 21485989))) (.spC (.spT (.lf 26724589 26724589) (.lf 29175807 29373144)) (.spT (.lf 26715343 26715343) (.lf 29161568 29358905)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16251112 16251112) (.lf 21478689 21478689)) (.spT (.lf 16245691 16245691) (.lf 21471525 21471525))) (.spC (.spT (.lf 26706266 26706266) (.lf 29161574 29347205)) (.spT (.lf 26697358 26697358) (.lf 29147342 29332973)))) (.spT (.spC (.spT (.lf 16240374 16240374) (.lf 21464497 21464497)) (.spT (.lf 16235158 16235158) (.lf 21457604 21457604))) (.spC (.spT (.lf 26688619 26688619) (.lf 29133110 29318725)) (.spT (.lf 26680049 26680049) (.lf 29133110 29318725))))) (.spC (.spT (.spC (.spT (.lf 16230045 16230045) (.lf 21450846 21450846)) (.spT (.lf 16225034 16225034) (.lf 21444223 21444223))) (.spC (.spT (.lf 26671646 26671646) (.lf 29118878 29307005)) (.spT (.lf 26663411 26663411) (.lf 29118878 29292786)))) (.spT (.spC (.spT (.lf 16220125 16220125) (.lf 21437734 21437734)) (.spT (.lf 16215317 16215317) (.lf 21431380 21431380))) (.spC (.spT (.lf 26655343 26655343) (.lf 29104667 29278559)) (.spT (.lf 26647442 26647442) (.lf 29104667 29264348))))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16210610 16210610) (.lf 21425159 21425159)) (.spT (.lf 16206005 16206005) (.lf 21419072 21419072))) (.spC (.spT (.lf 26639708 26639708) (.lf 29090337 29252540)) (.spT (.lf 26632140 26632140) (.lf 29090337 29252540)))) (.spT (.spC (.spT (.lf 16201500 16201500) (.lf 21413119 21413119)) (.spT (.lf 16197097 16197097) (.lf 21407299 21407299))) (.spC (.spT (.lf 26624737 26624737) (.lf 29076133 29238320)) (.spT (.lf 26617500 26617500) (.lf 29076133 29224123))))) (.spC (.spT (.spC (.spT (.lf 16192794 16192794) (.lf 21401611 21401611)) (.spT (.lf 16188591 16188591) (.lf 21396057 21396057))) (.spC (.spT (.lf 26610429 26610429) (.lf 29076147 29226656)) (.spT (.lf 26603522 26603522) (.lf 29061957 29212466)))) (.spT (.spC (.spT (.lf 16184488 16184488) (.lf 21390634 21390634)) (.spT (.lf 16180486 16180486) (.lf 21385344 21385344))) (.spC (.spT (.lf 26596780 26596780) (.lf 29061950 29198259)) (.spT (.lf 26590203 26590203) (.lf 29061950 29198259)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16176583 16176583) (.lf 21380186 21380186)) (.spT (.lf 16172780 16172780) (.lf 21375160 21375160))) (.spC (.spT (.lf 26583789 26583789) (.lf 29047780 29186634)) (.spT (.lf 26577540 26577540) (.lf 29047780 29172450)))) (.spT (.spC (.spT (.lf 16169077 16169077) (.lf 21370265 21370265)) (.spT (.lf 16165473 16165473) (.lf 21365502 21365502))) (.spC (.spT (.lf 26571454 26571454) (.lf 29033604 29168368)) (.spT (.lf 26565531 26565531) (.lf 29033604 29154192))))) (.spC (.spT (.spC (.spT (.lf 16161968 16161968) (.lf 21360869 21360869)) (.spT (.lf 16158562 16158562) (.lf 21356368 21356368))) (.spC (.spT (.lf 26559771 26559771) (.lf 29033597 29154172)) (.spT (.lf 26554174 26554174) (.lf 29019427 29140003)))) (.spT (.spC (.spT (.lf 16155255 16155255) (.lf 21351997 21351997)) (.spT (.lf 16152047 16152047) (.lf 21347757 21347757))) (.spC (.spT (.lf 26548739 26548739) (.lf 29019427 29142527)) (.spT (.lf 26543467 26543467) (.lf 29019427 29128358))))))) = true) :=
  ⟨c4_B1a_sub_177, c4_B1a_sub_178, c4_B1a_sub_179⟩
