-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:47:28.470963+00:00
-- url     : https://prove2.me/submissions/c3ce11bc-da8c-4268-9e42-20ea149e3d23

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

private theorem c4_B1b_sub_19_p0 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9221264 9221264) (.lf 9816415 10865502)) (.spT (.lf 9206593 9206593) (.lf 9806838 10855925))) (.lf 14864524 14864524)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_19_p1 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9191983 9191983) (.lf 9802084 10838737)) (.spT (.lf 9177432 9177432) (.lf 9778200 10819630))) (.lf 14837992 14837992)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_19_p2 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19385006 19385006) (.lf 20513069 22753263)) (.spT (.lf 19360625 19360625) (.lf 20482991 22723185))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_19_p3 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9162942 9162942) (.lf 9763888 10806554)) (.spT (.lf 9148511 9148511) (.lf 9754353 10787484))) (.lf 14811696 14811696)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_19_p4 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9134138 9134138) (.lf 9741071 10776373)) (.spT (.lf 9119825 9119825) (.lf 9726865 10757431))) (.lf 14785632 14785632)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_19_p5 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19336477 19336477) (.lf 20463086 22699258)) (.spT (.lf 19312558 19312558) (.lf 20453089 22679265))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_19_p6 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9105569 9105569) (.lf 9711585 10745727)) (.spT (.lf 9091372 9091372) (.lf 9702092 10731487))) (.lf 14759798 14759798)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_19_p7 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9077232 9077232) (.lf 9688925 10717622)) (.spT (.lf 9063149 9063149) (.lf 9670056 10698754))) (.lf 14734191 14734191)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_19_p8 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19288866 19288866) (.lf 20423128 22657897)) (.spT (.lf 19265397 19265397) (.lf 20403193 22627995))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_19_p9 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9049124 9049124) (.lf 9660594 10685640)) (.spT (.lf 9035154 9035154) (.lf 9651188 10671530))) (.lf 14708808 14708808)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_19_p10 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9021241 9021241) (.lf 9637014 10660383)) (.spT (.lf 9007384 9007384) (.lf 9622931 10641607))) (.lf 14683646 14683646)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_19_p11 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19242149 19242149) (.lf 20373350 22608752)) (.spT (.lf 19219119 19219119) (.lf 20363411 22578937))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_19 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9221264 9221264) (.lf 9816415 10865502)) (.spT (.lf 9206593 9206593) (.lf 9806838 10855925))) (.lf 14864524 14864524)) (.spT (.spC (.spT (.lf 9191983 9191983) (.lf 9802084 10838737)) (.spT (.lf 9177432 9177432) (.lf 9778200 10819630))) (.lf 14837992 14837992))) (.spC (.spT (.lf 19385006 19385006) (.lf 20513069 22753263)) (.spT (.lf 19360625 19360625) (.lf 20482991 22723185)))) (.spT (.spC (.spT (.spC (.spT (.lf 9162942 9162942) (.lf 9763888 10806554)) (.spT (.lf 9148511 9148511) (.lf 9754353 10787484))) (.lf 14811696 14811696)) (.spT (.spC (.spT (.lf 9134138 9134138) (.lf 9741071 10776373)) (.spT (.lf 9119825 9119825) (.lf 9726865 10757431))) (.lf 14785632 14785632))) (.spC (.spT (.lf 19336477 19336477) (.lf 20463086 22699258)) (.spT (.lf 19312558 19312558) (.lf 20453089 22679265))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9105569 9105569) (.lf 9711585 10745727)) (.spT (.lf 9091372 9091372) (.lf 9702092 10731487))) (.lf 14759798 14759798)) (.spT (.spC (.spT (.lf 9077232 9077232) (.lf 9688925 10717622)) (.spT (.lf 9063149 9063149) (.lf 9670056 10698754))) (.lf 14734191 14734191))) (.spC (.spT (.lf 19288866 19288866) (.lf 20423128 22657897)) (.spT (.lf 19265397 19265397) (.lf 20403193 22627995)))) (.spT (.spC (.spT (.spC (.spT (.lf 9049124 9049124) (.lf 9660594 10685640)) (.spT (.lf 9035154 9035154) (.lf 9651188 10671530))) (.lf 14708808 14708808)) (.spT (.spC (.spT (.lf 9021241 9021241) (.lf 9637014 10660383)) (.spT (.lf 9007384 9007384) (.lf 9622931 10641607))) (.lf 14683646 14683646))) (.spC (.spT (.lf 19242149 19242149) (.lf 20373350 22608752)) (.spT (.lf 19219119 19219119) (.lf 20363411 22578937)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208831820592463946988451266560, 0, true⟩) (by decide +kernel) c4_B1b_sub_19_p0 c4_B1b_sub_19_p1) c4_B1b_sub_19_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208841491999020864021848915968, 0, true⟩) (by decide +kernel) c4_B1b_sub_19_p3 c4_B1b_sub_19_p4) c4_B1b_sub_19_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208851163405577781055246565376, 0, true⟩) (by decide +kernel) c4_B1b_sub_19_p6 c4_B1b_sub_19_p7) c4_B1b_sub_19_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208860834812134698088644214784, 0, true⟩) (by decide +kernel) c4_B1b_sub_19_p9 c4_B1b_sub_19_p10) c4_B1b_sub_19_p11)))

private theorem c4_B1b_sub_20_p0 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8993582 8993582) (.lf 9608977 10629542)) (.spT (.lf 8979835 8979835) (.lf 9599606 10615487))) (.lf 14658703 14658703)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_20_p1 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8966144 8966144) (.lf 9585496 10599696)) (.spT (.lf 8952506 8952506) (.lf 9571469 10585669))) (.lf 14633976 14633976)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_20_p2 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19196304 19196304) (.lf 20336928 22548027)) (.spT (.lf 19173702 19173702) (.lf 20326988 22538087))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_20_p3 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8938923 8938923) (.lf 9557870 10570170)) (.spT (.lf 8925394 8925394) (.lf 9548536 10556170))) (.lf 14609462 14609462)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_20_p4 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8911918 8911918) (.lf 9534580 10541631)) (.spT (.lf 8898495 8898495) (.lf 9520607 10527657))) (.lf 14585159 14585159)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_20_p5 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19151311 19151311) (.lf 20307157 22514351)) (.spT (.lf 19129126 19129126) (.lf 20287326 22484605))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_20_p6 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8885126 8885126) (.lf 9510826 10514604)) (.spT (.lf 8871808 8871808) (.lf 9496888 10505312))) (.lf 14561064 14561064)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_20_p7 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8858544 8858544) (.lf 9487522 10484974)) (.spT (.lf 8845331 8845331) (.lf 9468974 10475699))) (.lf 14537175 14537175)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_20_p8 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19107147 19107147) (.lf 20270315 22458336)) (.spT (.lf 19085371 19085371) (.lf 20250481 22438502))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_20_p9 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8832169 8832169) (.lf 9461145 10455506)) (.spT (.lf 8819059 8819059) (.lf 9451932 10446294))) (.lf 14513489 14513489)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_20_p10 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8806000 8806000) (.lf 9442738 10435459)) (.spT (.lf 8792992 8792992) (.lf 9424349 10417070))) (.lf 14490004 14490004)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_20_p11 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19063794 19063794) (.lf 20230763 22422086)) (.spT (.lf 19042415 19042415) (.lf 20210968 22402290))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_20 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8993582 8993582) (.lf 9608977 10629542)) (.spT (.lf 8979835 8979835) (.lf 9599606 10615487))) (.lf 14658703 14658703)) (.spT (.spC (.spT (.lf 8966144 8966144) (.lf 9585496 10599696)) (.spT (.lf 8952506 8952506) (.lf 9571469 10585669))) (.lf 14633976 14633976))) (.spC (.spT (.lf 19196304 19196304) (.lf 20336928 22548027)) (.spT (.lf 19173702 19173702) (.lf 20326988 22538087)))) (.spT (.spC (.spT (.spC (.spT (.lf 8938923 8938923) (.lf 9557870 10570170)) (.spT (.lf 8925394 8925394) (.lf 9548536 10556170))) (.lf 14609462 14609462)) (.spT (.spC (.spT (.lf 8911918 8911918) (.lf 9534580 10541631)) (.spT (.lf 8898495 8898495) (.lf 9520607 10527657))) (.lf 14585159 14585159))) (.spC (.spT (.lf 19151311 19151311) (.lf 20307157 22514351)) (.spT (.lf 19129126 19129126) (.lf 20287326 22484605))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8885126 8885126) (.lf 9510826 10514604)) (.spT (.lf 8871808 8871808) (.lf 9496888 10505312))) (.lf 14561064 14561064)) (.spT (.spC (.spT (.lf 8858544 8858544) (.lf 9487522 10484974)) (.spT (.lf 8845331 8845331) (.lf 9468974 10475699))) (.lf 14537175 14537175))) (.spC (.spT (.lf 19107147 19107147) (.lf 20270315 22458336)) (.spT (.lf 19085371 19085371) (.lf 20250481 22438502)))) (.spT (.spC (.spT (.spC (.spT (.lf 8832169 8832169) (.lf 9461145 10455506)) (.spT (.lf 8819059 8819059) (.lf 9451932 10446294))) (.lf 14513489 14513489)) (.spT (.spC (.spT (.lf 8806000 8806000) (.lf 9442738 10435459)) (.spT (.lf 8792992 8792992) (.lf 9424349 10417070))) (.lf 14490004 14490004))) (.spC (.spT (.lf 19063794 19063794) (.lf 20230763 22422086)) (.spT (.lf 19042415 19042415) (.lf 20210968 22402290)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208870506218691615122041864192, 0, true⟩) (by decide +kernel) c4_B1b_sub_20_p0 c4_B1b_sub_20_p1) c4_B1b_sub_20_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208880177625248532155439513600, 0, true⟩) (by decide +kernel) c4_B1b_sub_20_p3 c4_B1b_sub_20_p4) c4_B1b_sub_20_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208889849031805449188837163008, 0, true⟩) (by decide +kernel) c4_B1b_sub_20_p6 c4_B1b_sub_20_p7) c4_B1b_sub_20_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208899520438362366222234812416, 0, true⟩) (by decide +kernel) c4_B1b_sub_20_p9 c4_B1b_sub_20_p10) c4_B1b_sub_20_p11)))

private theorem c4_B1b_sub_21_p0 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 37363976 42084407) (.lf 37363976 42084407)) (.spC (.lf 37037177 41721297) (.lf 37037177 41721297))) (.spC (.spC (.lf 36749853 41397873) (.lf 36749853 41397873)) (.spC (.lf 36499367 41057928) (.lf 36499367 41057928)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_21_p1 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 36251025 40757254) (.spT (.lf 34142441 34142441) (.lf 36180223 40686451))) (.spC (.spT (.lf 34010853 34010853) (.lf 36074355 40545285)) (.spT (.lf 33883355 33883355) (.lf 35968823 40422165)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_21_p2 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33759780 33759780) (.lf 35863842 40282237)) (.spT (.lf 33639968 33639968) (.lf 35758977 40159894))) (.spC (.spT (.lf 33523770 33523770) (.lf 35654452 40020619)) (.spT (.lf 33411044 33411044) (.lf 35550098 39916264)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_21_p3 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33301653 33301653) (.lf 35450345 39782523)) (.spT (.lf 33195470 33195470) (.lf 35381174 39678766))) (.spC (.spT (.lf 33092373 33092373) (.lf 35277753 39575447)) (.spT (.lf 32992246 32992246) (.lf 35208919 39472195)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_21_p4 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32894979 32894979) (.lf 35105497 39368974)) (.spT (.lf 32800467 32800467) (.lf 35036999 39266227))) (.spC (.spT (.lf 32708610 32708610) (.lf 34951709 39181004)) (.spT (.lf 32619314 32619314) (.lf 34883477 39078656)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_21_p5 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32532487 32532487) (.lf 34799304 38994378)) (.spT (.lf 32448043 32448043) (.lf 34731403 38892526))) (.spC (.spT (.lf 32365900 32365900) (.lf 34663634 38824724)) (.spT (.lf 32285978 32285978) (.lf 34595998 38723270)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_21_p6 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32208202 32208202) (.lf 34528492 38638921)) (.spT (.lf 32132501 32132501) (.lf 34461119 38571548))) (.spC (.spT (.lf 32058805 32058805) (.lf 34410738 38487562)) (.spT (.lf 31987049 31987049) (.lf 34360356 38420387)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_21 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 37363976 42084407) (.lf 37363976 42084407)) (.spC (.lf 37037177 41721297) (.lf 37037177 41721297))) (.spC (.spC (.lf 36749853 41397873) (.lf 36749853 41397873)) (.spC (.lf 36499367 41057928) (.lf 36499367 41057928)))) (.spC (.spC (.spC (.lf 36251025 40757254) (.spT (.lf 34142441 34142441) (.lf 36180223 40686451))) (.spC (.spT (.lf 34010853 34010853) (.lf 36074355 40545285)) (.spT (.lf 33883355 33883355) (.lf 35968823 40422165)))) (.spC (.spC (.spT (.lf 33759780 33759780) (.lf 35863842 40282237)) (.spT (.lf 33639968 33639968) (.lf 35758977 40159894))) (.spC (.spT (.lf 33523770 33523770) (.lf 35654452 40020619)) (.spT (.lf 33411044 33411044) (.lf 35550098 39916264)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33301653 33301653) (.lf 35450345 39782523)) (.spT (.lf 33195470 33195470) (.lf 35381174 39678766))) (.spC (.spT (.lf 33092373 33092373) (.lf 35277753 39575447)) (.spT (.lf 32992246 32992246) (.lf 35208919 39472195)))) (.spC (.spC (.spT (.lf 32894979 32894979) (.lf 35105497 39368974)) (.spT (.lf 32800467 32800467) (.lf 35036999 39266227))) (.spC (.spT (.lf 32708610 32708610) (.lf 34951709 39181004)) (.spT (.lf 32619314 32619314) (.lf 34883477 39078656))))) (.spC (.spC (.spC (.spT (.lf 32532487 32532487) (.lf 34799304 38994378)) (.spT (.lf 32448043 32448043) (.lf 34731403 38892526))) (.spC (.spT (.lf 32365900 32365900) (.lf 34663634 38824724)) (.spT (.lf 32285978 32285978) (.lf 34595998 38723270)))) (.spC (.spC (.spT (.lf 32208202 32208202) (.lf 34528492 38638921)) (.spT (.lf 32132501 32132501) (.lf 34461119 38571548))) (.spC (.spT (.lf 32058805 32058805) (.lf 34410738 38487562)) (.spT (.lf 31987049 31987049) (.lf 34360356 38420387))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) c4_B1b_sub_21_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B1b_sub_21_p1 c4_B1b_sub_21_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B1b_sub_21_p3 c4_B1b_sub_21_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B1b_sub_21_p5 c4_B1b_sub_21_p6)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9221264 9221264) (.lf 9816415 10865502)) (.spT (.lf 9206593 9206593) (.lf 9806838 10855925))) (.lf 14864524 14864524)) (.spT (.spC (.spT (.lf 9191983 9191983) (.lf 9802084 10838737)) (.spT (.lf 9177432 9177432) (.lf 9778200 10819630))) (.lf 14837992 14837992))) (.spC (.spT (.lf 19385006 19385006) (.lf 20513069 22753263)) (.spT (.lf 19360625 19360625) (.lf 20482991 22723185)))) (.spT (.spC (.spT (.spC (.spT (.lf 9162942 9162942) (.lf 9763888 10806554)) (.spT (.lf 9148511 9148511) (.lf 9754353 10787484))) (.lf 14811696 14811696)) (.spT (.spC (.spT (.lf 9134138 9134138) (.lf 9741071 10776373)) (.spT (.lf 9119825 9119825) (.lf 9726865 10757431))) (.lf 14785632 14785632))) (.spC (.spT (.lf 19336477 19336477) (.lf 20463086 22699258)) (.spT (.lf 19312558 19312558) (.lf 20453089 22679265))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9105569 9105569) (.lf 9711585 10745727)) (.spT (.lf 9091372 9091372) (.lf 9702092 10731487))) (.lf 14759798 14759798)) (.spT (.spC (.spT (.lf 9077232 9077232) (.lf 9688925 10717622)) (.spT (.lf 9063149 9063149) (.lf 9670056 10698754))) (.lf 14734191 14734191))) (.spC (.spT (.lf 19288866 19288866) (.lf 20423128 22657897)) (.spT (.lf 19265397 19265397) (.lf 20403193 22627995)))) (.spT (.spC (.spT (.spC (.spT (.lf 9049124 9049124) (.lf 9660594 10685640)) (.spT (.lf 9035154 9035154) (.lf 9651188 10671530))) (.lf 14708808 14708808)) (.spT (.spC (.spT (.lf 9021241 9021241) (.lf 9637014 10660383)) (.spT (.lf 9007384 9007384) (.lf 9622931 10641607))) (.lf 14683646 14683646))) (.spC (.spT (.lf 19242149 19242149) (.lf 20373350 22608752)) (.spT (.lf 19219119 19219119) (.lf 20363411 22578937)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8993582 8993582) (.lf 9608977 10629542)) (.spT (.lf 8979835 8979835) (.lf 9599606 10615487))) (.lf 14658703 14658703)) (.spT (.spC (.spT (.lf 8966144 8966144) (.lf 9585496 10599696)) (.spT (.lf 8952506 8952506) (.lf 9571469 10585669))) (.lf 14633976 14633976))) (.spC (.spT (.lf 19196304 19196304) (.lf 20336928 22548027)) (.spT (.lf 19173702 19173702) (.lf 20326988 22538087)))) (.spT (.spC (.spT (.spC (.spT (.lf 8938923 8938923) (.lf 9557870 10570170)) (.spT (.lf 8925394 8925394) (.lf 9548536 10556170))) (.lf 14609462 14609462)) (.spT (.spC (.spT (.lf 8911918 8911918) (.lf 9534580 10541631)) (.spT (.lf 8898495 8898495) (.lf 9520607 10527657))) (.lf 14585159 14585159))) (.spC (.spT (.lf 19151311 19151311) (.lf 20307157 22514351)) (.spT (.lf 19129126 19129126) (.lf 20287326 22484605))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8885126 8885126) (.lf 9510826 10514604)) (.spT (.lf 8871808 8871808) (.lf 9496888 10505312))) (.lf 14561064 14561064)) (.spT (.spC (.spT (.lf 8858544 8858544) (.lf 9487522 10484974)) (.spT (.lf 8845331 8845331) (.lf 9468974 10475699))) (.lf 14537175 14537175))) (.spC (.spT (.lf 19107147 19107147) (.lf 20270315 22458336)) (.spT (.lf 19085371 19085371) (.lf 20250481 22438502)))) (.spT (.spC (.spT (.spC (.spT (.lf 8832169 8832169) (.lf 9461145 10455506)) (.spT (.lf 8819059 8819059) (.lf 9451932 10446294))) (.lf 14513489 14513489)) (.spT (.spC (.spT (.lf 8806000 8806000) (.lf 9442738 10435459)) (.spT (.lf 8792992 8792992) (.lf 9424349 10417070))) (.lf 14490004 14490004))) (.spC (.spT (.lf 19063794 19063794) (.lf 20230763 22422086)) (.spT (.lf 19042415 19042415) (.lf 20210968 22402290)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 37363976 42084407) (.lf 37363976 42084407)) (.spC (.lf 37037177 41721297) (.lf 37037177 41721297))) (.spC (.spC (.lf 36749853 41397873) (.lf 36749853 41397873)) (.spC (.lf 36499367 41057928) (.lf 36499367 41057928)))) (.spC (.spC (.spC (.lf 36251025 40757254) (.spT (.lf 34142441 34142441) (.lf 36180223 40686451))) (.spC (.spT (.lf 34010853 34010853) (.lf 36074355 40545285)) (.spT (.lf 33883355 33883355) (.lf 35968823 40422165)))) (.spC (.spC (.spT (.lf 33759780 33759780) (.lf 35863842 40282237)) (.spT (.lf 33639968 33639968) (.lf 35758977 40159894))) (.spC (.spT (.lf 33523770 33523770) (.lf 35654452 40020619)) (.spT (.lf 33411044 33411044) (.lf 35550098 39916264)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33301653 33301653) (.lf 35450345 39782523)) (.spT (.lf 33195470 33195470) (.lf 35381174 39678766))) (.spC (.spT (.lf 33092373 33092373) (.lf 35277753 39575447)) (.spT (.lf 32992246 32992246) (.lf 35208919 39472195)))) (.spC (.spC (.spT (.lf 32894979 32894979) (.lf 35105497 39368974)) (.spT (.lf 32800467 32800467) (.lf 35036999 39266227))) (.spC (.spT (.lf 32708610 32708610) (.lf 34951709 39181004)) (.spT (.lf 32619314 32619314) (.lf 34883477 39078656))))) (.spC (.spC (.spC (.spT (.lf 32532487 32532487) (.lf 34799304 38994378)) (.spT (.lf 32448043 32448043) (.lf 34731403 38892526))) (.spC (.spT (.lf 32365900 32365900) (.lf 34663634 38824724)) (.spT (.lf 32285978 32285978) (.lf 34595998 38723270)))) (.spC (.spC (.spT (.lf 32208202 32208202) (.lf 34528492 38638921)) (.spT (.lf 32132501 32132501) (.lf 34461119 38571548))) (.spC (.spT (.lf 32058805 32058805) (.lf 34410738 38487562)) (.spT (.lf 31987049 31987049) (.lf 34360356 38420387))))))) = true) :=
  ⟨c4_B1b_sub_19, c4_B1b_sub_20, c4_B1b_sub_21⟩
