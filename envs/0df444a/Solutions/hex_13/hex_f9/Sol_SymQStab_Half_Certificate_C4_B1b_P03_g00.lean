-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:53.708516+00:00
-- url     : https://prove2.me/submissions/211dc832-5210-4849-9852-7b8c4c62dd8c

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

private theorem c4_B1b_sub_57_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10972940 10972940) (.lf 11848287 12790875)) (.spT (.lf 10955060 10955060) (.lf 11825123 12767711))) (.lf 17782475 17782475)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_57_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10937263 10937263) (.lf 11813598 12749548)) (.spT (.lf 10919550 10919550) (.lf 11802038 12737989))) (.lf 17753370 17753370)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_57_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23237264 23237264) (.lf 24904378 26943287)) (.spT (.lf 23213348 23213348) (.lf 24892218 26931126))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_57_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10901919 10901919) (.lf 11780328 12718444)) (.spT (.lf 10884371 10884371) (.lf 11768847 12695480))) (.lf 17724583 17724583)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_57_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10866904 10866904) (.lf 11745838 12678463)) (.spT (.lf 10849518 10849518) (.lf 11734379 12661274))) (.lf 17696112 17696112)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_57_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23189742 23189742) (.lf 24867897 26908242)) (.spT (.lf 23166441 23166441) (.lf 24855767 26883981))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_57_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10832212 10832212) (.lf 11717232 12644456)) (.spT (.lf 10814987 10814987) (.lf 11705800 12627309))) (.lf 17667952 17667952)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_57_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10797840 10797840) (.lf 11688502 12610652)) (.spT (.lf 10780773 10780773) (.lf 11671405 12593556))) (.lf 17640098 17640098)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_57_p8 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23143441 23143441) (.lf 24831535 26861170)) (.spT (.lf 23120738 23120738) (.lf 24807332 26836967))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_57_p9 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10763784 10763784) (.lf 11660094 12579648)) (.spT (.lf 10746872 10746872) (.lf 11637320 12556874))) (.lf 17612546 17612546)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_57_p10 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10730038 10730038) (.lf 11631568 12543110)) (.spT (.lf 10713280 10713280) (.lf 11608828 12526054))) (.lf 17585292 17585292)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_57_p11 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23098328 23098328) (.lf 24795113 26814077)) (.spT (.lf 23076206 23076206) (.lf 24770970 26789934))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_57 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10972940 10972940) (.lf 11848287 12790875)) (.spT (.lf 10955060 10955060) (.lf 11825123 12767711))) (.lf 17782475 17782475)) (.spT (.spC (.spT (.lf 10937263 10937263) (.lf 11813598 12749548)) (.spT (.lf 10919550 10919550) (.lf 11802038 12737989))) (.lf 17753370 17753370))) (.spC (.spT (.lf 23237264 23237264) (.lf 24904378 26943287)) (.spT (.lf 23213348 23213348) (.lf 24892218 26931126)))) (.spT (.spC (.spT (.spC (.spT (.lf 10901919 10901919) (.lf 11780328 12718444)) (.spT (.lf 10884371 10884371) (.lf 11768847 12695480))) (.lf 17724583 17724583)) (.spT (.spC (.spT (.lf 10866904 10866904) (.lf 11745838 12678463)) (.spT (.lf 10849518 10849518) (.lf 11734379 12661274))) (.lf 17696112 17696112))) (.spC (.spT (.lf 23189742 23189742) (.lf 24867897 26908242)) (.spT (.lf 23166441 23166441) (.lf 24855767 26883981))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10832212 10832212) (.lf 11717232 12644456)) (.spT (.lf 10814987 10814987) (.lf 11705800 12627309))) (.lf 17667952 17667952)) (.spT (.spC (.spT (.lf 10797840 10797840) (.lf 11688502 12610652)) (.spT (.lf 10780773 10780773) (.lf 11671405 12593556))) (.lf 17640098 17640098))) (.spC (.spT (.lf 23143441 23143441) (.lf 24831535 26861170)) (.spT (.lf 23120738 23120738) (.lf 24807332 26836967)))) (.spT (.spC (.spT (.spC (.spT (.lf 10763784 10763784) (.lf 11660094 12579648)) (.spT (.lf 10746872 10746872) (.lf 11637320 12556874))) (.lf 17612546 17612546)) (.spT (.spC (.spT (.lf 10730038 10730038) (.lf 11631568 12543110)) (.spT (.lf 10713280 10713280) (.lf 11608828 12526054))) (.lf 17585292 17585292))) (.spC (.spT (.lf 23098328 23098328) (.lf 24795113 26814077)) (.spT (.lf 23076206 23076206) (.lf 24770970 26789934)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩) (by decide +kernel) c4_B1b_sub_57_p0 c4_B1b_sub_57_p1) c4_B1b_sub_57_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩) (by decide +kernel) c4_B1b_sub_57_p3 c4_B1b_sub_57_p4) c4_B1b_sub_57_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩) (by decide +kernel) c4_B1b_sub_57_p6 c4_B1b_sub_57_p7) c4_B1b_sub_57_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩) (by decide +kernel) c4_B1b_sub_57_p9 c4_B1b_sub_57_p10) c4_B1b_sub_57_p11)))

private theorem c4_B1b_sub_58_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10696599 10696599) (.lf 11598069 12508144)) (.spT (.lf 10679993 10679993) (.lf 11581071 12491147))) (.lf 17558332 17558332)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_58_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10663462 10663462) (.lf 11564714 12472473)) (.spT (.lf 10647006 10647006) (.lf 11553420 12455533))) (.lf 17531662 17531662)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_58_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23054369 23054369) (.lf 24765888 26759571)) (.spT (.lf 23032812 23032812) (.lf 24741655 26735339))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_58_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10630624 10630624) (.lf 11536937 12443125)) (.spT (.lf 10614316 10614316) (.lf 11525681 12426242))) (.lf 17505278 17505278)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_58_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10598081 10598081) (.lf 11514491 12410063)) (.spT (.lf 10581919 10581919) (.lf 11492046 12393229))) (.lf 17479177 17479177)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_58_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23011532 23011532) (.lf 24729657 26727671)) (.spT (.lf 22990525 22990525) (.lf 24717564 26703486))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_58_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10565828 10565828) (.lf 11480831 12375263)) (.spT (.lf 10549810 10549810) (.lf 11464022 12358453))) (.lf 17453353 17453353)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_58_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10533862 10533862) (.lf 11450265 12345100)) (.spT (.lf 10517986 10517986) (.lf 11439094 12328343))) (.lf 17427804 17427804)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_58_p8 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22969788 22969788) (.lf 24693526 26690485)) (.spT (.lf 22949316 22949316) (.lf 24681462 26654295))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_58_p9 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10502179 10502179) (.lf 11416784 12307703)) (.spT (.lf 10486443 10486443) (.lf 11411210 12296554))) (.lf 17402526 17402526)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_58_p10 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10470776 10470776) (.lf 11391888 12283201)) (.spT (.lf 10455178 10455178) (.lf 11380774 12260973))) (.lf 17377516 17377516)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_58_p11 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22929106 22929106) (.lf 24669446 26644020)) (.spT (.lf 22909154 22909154) (.lf 24645367 26619940))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_58 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10696599 10696599) (.lf 11598069 12508144)) (.spT (.lf 10679993 10679993) (.lf 11581071 12491147))) (.lf 17558332 17558332)) (.spT (.spC (.spT (.lf 10663462 10663462) (.lf 11564714 12472473)) (.spT (.lf 10647006 10647006) (.lf 11553420 12455533))) (.lf 17531662 17531662))) (.spC (.spT (.lf 23054369 23054369) (.lf 24765888 26759571)) (.spT (.lf 23032812 23032812) (.lf 24741655 26735339)))) (.spT (.spC (.spT (.spC (.spT (.lf 10630624 10630624) (.lf 11536937 12443125)) (.spT (.lf 10614316 10614316) (.lf 11525681 12426242))) (.lf 17505278 17505278)) (.spT (.spC (.spT (.lf 10598081 10598081) (.lf 11514491 12410063)) (.spT (.lf 10581919 10581919) (.lf 11492046 12393229))) (.lf 17479177 17479177))) (.spC (.spT (.lf 23011532 23011532) (.lf 24729657 26727671)) (.spT (.lf 22990525 22990525) (.lf 24717564 26703486))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10565828 10565828) (.lf 11480831 12375263)) (.spT (.lf 10549810 10549810) (.lf 11464022 12358453))) (.lf 17453353 17453353)) (.spT (.spC (.spT (.lf 10533862 10533862) (.lf 11450265 12345100)) (.spT (.lf 10517986 10517986) (.lf 11439094 12328343))) (.lf 17427804 17427804))) (.spC (.spT (.lf 22969788 22969788) (.lf 24693526 26690485)) (.spT (.lf 22949316 22949316) (.lf 24681462 26654295)))) (.spT (.spC (.spT (.spC (.spT (.lf 10502179 10502179) (.lf 11416784 12307703)) (.spT (.lf 10486443 10486443) (.lf 11411210 12296554))) (.lf 17402526 17402526)) (.spT (.spC (.spT (.lf 10470776 10470776) (.lf 11391888 12283201)) (.spT (.lf 10455178 10455178) (.lf 11380774 12260973))) (.lf 17377516 17377516))) (.spC (.spT (.lf 22929106 22929106) (.lf 24669446 26644020)) (.spT (.lf 22909154 22909154) (.lf 24645367 26619940)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩) (by decide +kernel) c4_B1b_sub_58_p0 c4_B1b_sub_58_p1) c4_B1b_sub_58_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩) (by decide +kernel) c4_B1b_sub_58_p3 c4_B1b_sub_58_p4) c4_B1b_sub_58_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩) (by decide +kernel) c4_B1b_sub_58_p6 c4_B1b_sub_58_p7) c4_B1b_sub_58_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩) (by decide +kernel) c4_B1b_sub_58_p9 c4_B1b_sub_58_p10) c4_B1b_sub_58_p11)))

private theorem c4_B1b_sub_59_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10439648 10439648) (.lf 11359621 12243013)) (.spT (.lf 10424186 10424186) (.lf 11354074 12231920))) (.lf 17352769 17352769)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_59_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10408792 10408792) (.lf 11337725 12214249)) (.spT (.lf 10393465 10393465) (.lf 11326674 12197673))) (.lf 17328283 17328283)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_59_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22889457 22889457) (.lf 24623563 26599788)) (.spT (.lf 22870012 22870012) (.lf 24623563 26587776))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_59_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10378205 10378205) (.lf 11310088 12186909)) (.spT (.lf 10363011 10363011) (.lf 11299059 12170366))) (.lf 17304053 17304053)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_59_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10347883 10347883) (.lf 11282048 12153996)) (.spT (.lf 10332820 10332820) (.lf 11271025 12137462))) (.lf 17280077 17280077)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_59_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22850816 22850816) (.lf 24599493 26565411)) (.spT (.lf 22831864 22831864) (.lf 24587505 26553423))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_59_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10317823 10317823) (.lf 11254922 12124016)) (.spT (.lf 10302890 10302890) (.lf 11243936 12107537))) (.lf 17256351 17256351)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_59_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10288021 10288021) (.lf 11227414 12094039)) (.spT (.lf 10273216 10273216) (.lf 11216439 12077576))) (.lf 17232873 17232873)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_59_p8 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22813154 22813154) (.lf 24575423 26531074)) (.spT (.lf 22794683 22794683) (.lf 24563459 26519109))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_59_p9 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10258474 10258474) (.lf 11204850 12064376)) (.spT (.lf 10243795 10243795) (.lf 11193908 12047962))) (.lf 17209638 17209638)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_59_p10 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10229179 10229179) (.lf 11177553 12034746)) (.spT (.lf 10214625 10214625) (.lf 11161156 12012883))) (.lf 17186644 17186644)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_59_p11 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22776447 22776447) (.lf 24542819 26497589)) (.spT (.lf 22758443 22758443) (.lf 24530841 26473634))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_59 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10439648 10439648) (.lf 11359621 12243013)) (.spT (.lf 10424186 10424186) (.lf 11354074 12231920))) (.lf 17352769 17352769)) (.spT (.spC (.spT (.lf 10408792 10408792) (.lf 11337725 12214249)) (.spT (.lf 10393465 10393465) (.lf 11326674 12197673))) (.lf 17328283 17328283))) (.spC (.spT (.lf 22889457 22889457) (.lf 24623563 26599788)) (.spT (.lf 22870012 22870012) (.lf 24623563 26587776)))) (.spT (.spC (.spT (.spC (.spT (.lf 10378205 10378205) (.lf 11310088 12186909)) (.spT (.lf 10363011 10363011) (.lf 11299059 12170366))) (.lf 17304053 17304053)) (.spT (.spC (.spT (.lf 10347883 10347883) (.lf 11282048 12153996)) (.spT (.lf 10332820 10332820) (.lf 11271025 12137462))) (.lf 17280077 17280077))) (.spC (.spT (.lf 22850816 22850816) (.lf 24599493 26565411)) (.spT (.lf 22831864 22831864) (.lf 24587505 26553423))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10317823 10317823) (.lf 11254922 12124016)) (.spT (.lf 10302890 10302890) (.lf 11243936 12107537))) (.lf 17256351 17256351)) (.spT (.spC (.spT (.lf 10288021 10288021) (.lf 11227414 12094039)) (.spT (.lf 10273216 10273216) (.lf 11216439 12077576))) (.lf 17232873 17232873))) (.spC (.spT (.lf 22813154 22813154) (.lf 24575423 26531074)) (.spT (.lf 22794683 22794683) (.lf 24563459 26519109)))) (.spT (.spC (.spT (.spC (.spT (.lf 10258474 10258474) (.lf 11204850 12064376)) (.spT (.lf 10243795 10243795) (.lf 11193908 12047962))) (.lf 17209638 17209638)) (.spT (.spC (.spT (.lf 10229179 10229179) (.lf 11177553 12034746)) (.spT (.lf 10214625 10214625) (.lf 11161156 12012883))) (.lf 17186644 17186644))) (.spC (.spT (.lf 22776447 22776447) (.lf 24542819 26497589)) (.spT (.lf 22758443 22758443) (.lf 24530841 26473634)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩) (by decide +kernel) c4_B1b_sub_59_p0 c4_B1b_sub_59_p1) c4_B1b_sub_59_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩) (by decide +kernel) c4_B1b_sub_59_p3 c4_B1b_sub_59_p4) c4_B1b_sub_59_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩) (by decide +kernel) c4_B1b_sub_59_p6 c4_B1b_sub_59_p7) c4_B1b_sub_59_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩) (by decide +kernel) c4_B1b_sub_59_p9 c4_B1b_sub_59_p10) c4_B1b_sub_59_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10972940 10972940) (.lf 11848287 12790875)) (.spT (.lf 10955060 10955060) (.lf 11825123 12767711))) (.lf 17782475 17782475)) (.spT (.spC (.spT (.lf 10937263 10937263) (.lf 11813598 12749548)) (.spT (.lf 10919550 10919550) (.lf 11802038 12737989))) (.lf 17753370 17753370))) (.spC (.spT (.lf 23237264 23237264) (.lf 24904378 26943287)) (.spT (.lf 23213348 23213348) (.lf 24892218 26931126)))) (.spT (.spC (.spT (.spC (.spT (.lf 10901919 10901919) (.lf 11780328 12718444)) (.spT (.lf 10884371 10884371) (.lf 11768847 12695480))) (.lf 17724583 17724583)) (.spT (.spC (.spT (.lf 10866904 10866904) (.lf 11745838 12678463)) (.spT (.lf 10849518 10849518) (.lf 11734379 12661274))) (.lf 17696112 17696112))) (.spC (.spT (.lf 23189742 23189742) (.lf 24867897 26908242)) (.spT (.lf 23166441 23166441) (.lf 24855767 26883981))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10832212 10832212) (.lf 11717232 12644456)) (.spT (.lf 10814987 10814987) (.lf 11705800 12627309))) (.lf 17667952 17667952)) (.spT (.spC (.spT (.lf 10797840 10797840) (.lf 11688502 12610652)) (.spT (.lf 10780773 10780773) (.lf 11671405 12593556))) (.lf 17640098 17640098))) (.spC (.spT (.lf 23143441 23143441) (.lf 24831535 26861170)) (.spT (.lf 23120738 23120738) (.lf 24807332 26836967)))) (.spT (.spC (.spT (.spC (.spT (.lf 10763784 10763784) (.lf 11660094 12579648)) (.spT (.lf 10746872 10746872) (.lf 11637320 12556874))) (.lf 17612546 17612546)) (.spT (.spC (.spT (.lf 10730038 10730038) (.lf 11631568 12543110)) (.spT (.lf 10713280 10713280) (.lf 11608828 12526054))) (.lf 17585292 17585292))) (.spC (.spT (.lf 23098328 23098328) (.lf 24795113 26814077)) (.spT (.lf 23076206 23076206) (.lf 24770970 26789934)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10696599 10696599) (.lf 11598069 12508144)) (.spT (.lf 10679993 10679993) (.lf 11581071 12491147))) (.lf 17558332 17558332)) (.spT (.spC (.spT (.lf 10663462 10663462) (.lf 11564714 12472473)) (.spT (.lf 10647006 10647006) (.lf 11553420 12455533))) (.lf 17531662 17531662))) (.spC (.spT (.lf 23054369 23054369) (.lf 24765888 26759571)) (.spT (.lf 23032812 23032812) (.lf 24741655 26735339)))) (.spT (.spC (.spT (.spC (.spT (.lf 10630624 10630624) (.lf 11536937 12443125)) (.spT (.lf 10614316 10614316) (.lf 11525681 12426242))) (.lf 17505278 17505278)) (.spT (.spC (.spT (.lf 10598081 10598081) (.lf 11514491 12410063)) (.spT (.lf 10581919 10581919) (.lf 11492046 12393229))) (.lf 17479177 17479177))) (.spC (.spT (.lf 23011532 23011532) (.lf 24729657 26727671)) (.spT (.lf 22990525 22990525) (.lf 24717564 26703486))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10565828 10565828) (.lf 11480831 12375263)) (.spT (.lf 10549810 10549810) (.lf 11464022 12358453))) (.lf 17453353 17453353)) (.spT (.spC (.spT (.lf 10533862 10533862) (.lf 11450265 12345100)) (.spT (.lf 10517986 10517986) (.lf 11439094 12328343))) (.lf 17427804 17427804))) (.spC (.spT (.lf 22969788 22969788) (.lf 24693526 26690485)) (.spT (.lf 22949316 22949316) (.lf 24681462 26654295)))) (.spT (.spC (.spT (.spC (.spT (.lf 10502179 10502179) (.lf 11416784 12307703)) (.spT (.lf 10486443 10486443) (.lf 11411210 12296554))) (.lf 17402526 17402526)) (.spT (.spC (.spT (.lf 10470776 10470776) (.lf 11391888 12283201)) (.spT (.lf 10455178 10455178) (.lf 11380774 12260973))) (.lf 17377516 17377516))) (.spC (.spT (.lf 22929106 22929106) (.lf 24669446 26644020)) (.spT (.lf 22909154 22909154) (.lf 24645367 26619940)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10439648 10439648) (.lf 11359621 12243013)) (.spT (.lf 10424186 10424186) (.lf 11354074 12231920))) (.lf 17352769 17352769)) (.spT (.spC (.spT (.lf 10408792 10408792) (.lf 11337725 12214249)) (.spT (.lf 10393465 10393465) (.lf 11326674 12197673))) (.lf 17328283 17328283))) (.spC (.spT (.lf 22889457 22889457) (.lf 24623563 26599788)) (.spT (.lf 22870012 22870012) (.lf 24623563 26587776)))) (.spT (.spC (.spT (.spC (.spT (.lf 10378205 10378205) (.lf 11310088 12186909)) (.spT (.lf 10363011 10363011) (.lf 11299059 12170366))) (.lf 17304053 17304053)) (.spT (.spC (.spT (.lf 10347883 10347883) (.lf 11282048 12153996)) (.spT (.lf 10332820 10332820) (.lf 11271025 12137462))) (.lf 17280077 17280077))) (.spC (.spT (.lf 22850816 22850816) (.lf 24599493 26565411)) (.spT (.lf 22831864 22831864) (.lf 24587505 26553423))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10317823 10317823) (.lf 11254922 12124016)) (.spT (.lf 10302890 10302890) (.lf 11243936 12107537))) (.lf 17256351 17256351)) (.spT (.spC (.spT (.lf 10288021 10288021) (.lf 11227414 12094039)) (.spT (.lf 10273216 10273216) (.lf 11216439 12077576))) (.lf 17232873 17232873))) (.spC (.spT (.lf 22813154 22813154) (.lf 24575423 26531074)) (.spT (.lf 22794683 22794683) (.lf 24563459 26519109)))) (.spT (.spC (.spT (.spC (.spT (.lf 10258474 10258474) (.lf 11204850 12064376)) (.spT (.lf 10243795 10243795) (.lf 11193908 12047962))) (.lf 17209638 17209638)) (.spT (.spC (.spT (.lf 10229179 10229179) (.lf 11177553 12034746)) (.spT (.lf 10214625 10214625) (.lf 11161156 12012883))) (.lf 17186644 17186644))) (.spC (.spT (.lf 22776447 22776447) (.lf 24542819 26497589)) (.spT (.lf 22758443 22758443) (.lf 24530841 26473634)))))) = true) :=
  ⟨c4_B1b_sub_57, c4_B1b_sub_58, c4_B1b_sub_59⟩
