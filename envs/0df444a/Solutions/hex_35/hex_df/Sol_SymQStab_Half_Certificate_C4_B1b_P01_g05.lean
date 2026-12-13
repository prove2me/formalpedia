-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P01_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:47.412945+00:00
-- url     : https://prove2.me/submissions/062f8ed3-207d-43df-82e3-1576512f6d7a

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

private theorem c4_B1b_sub_36_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10047081 10047081) (.lf 10755671 11765170)) (.spT (.lf 10030821 10030821) (.lf 10745188 11744204))) (.lf 16169098 16169098)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_36_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10014631 10014631) (.lf 10724181 11733603)) (.spT (.lf 9998513 9998513) (.lf 10713718 11712678))) (.lf 16140913 16140913)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_36_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21073223 21073223) (.lf 22422378 24581139)) (.spT (.lf 21048392 21048392) (.lf 22389484 24559210))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_36_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9982464 9982464) (.lf 10693526 11697938)) (.spT (.lf 9966485 9966485) (.lf 10683083 11682274))) (.lf 16113000 16113000)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_36_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9950575 9950575) (.lf 10667495 11662119)) (.spT (.lf 9934733 9934733) (.lf 10651876 11646500))) (.lf 16085356 16085356)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_36_p5 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21023827 21023827) (.lf 22378653 24529904)) (.spT (.lf 20999525 20999525) (.lf 22356778 24508028))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_36_p6 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9918960 9918960) (.lf 10641454 11634444)) (.spT (.lf 9903254 9903254) (.lf 10620670 11613660))) (.lf 16057978 16057978)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_36_p7 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9887616 9887616) (.lf 10610318 11603742)) (.spT (.lf 9872045 9872045) (.lf 10594761 11582998))) (.lf 16030861 16030861)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_36_p8 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20975481 20975481) (.lf 22334945 24482500)) (.spT (.lf 20951693 20951693) (.lf 22313134 24460688))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_36_p9 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9856540 9856540) (.lf 10584437 11569658)) (.spT (.lf 9841101 9841101) (.lf 10568910 11548955))) (.lf 16004004 16004004)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_36_p10 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9825728 9825728) (.lf 10553420 11536685)) (.spT (.lf 9810419 9810419) (.lf 10543084 11521180))) (.lf 15977401 15977401)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_36_p11 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20928157 20928157) (.lf 22302228 24431424)) (.spT (.lf 20904869 20904869) (.lf 22280470 24420545))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_36 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10047081 10047081) (.lf 10755671 11765170)) (.spT (.lf 10030821 10030821) (.lf 10745188 11744204))) (.lf 16169098 16169098)) (.spT (.spC (.spT (.lf 10014631 10014631) (.lf 10724181 11733603)) (.spT (.lf 9998513 9998513) (.lf 10713718 11712678))) (.lf 16140913 16140913))) (.spC (.spT (.lf 21073223 21073223) (.lf 22422378 24581139)) (.spT (.lf 21048392 21048392) (.lf 22389484 24559210)))) (.spT (.spC (.spT (.spC (.spT (.lf 9982464 9982464) (.lf 10693526 11697938)) (.spT (.lf 9966485 9966485) (.lf 10683083 11682274))) (.lf 16113000 16113000)) (.spT (.spC (.spT (.lf 9950575 9950575) (.lf 10667495 11662119)) (.spT (.lf 9934733 9934733) (.lf 10651876 11646500))) (.lf 16085356 16085356))) (.spC (.spT (.lf 21023827 21023827) (.lf 22378653 24529904)) (.spT (.lf 20999525 20999525) (.lf 22356778 24508028))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9918960 9918960) (.lf 10641454 11634444)) (.spT (.lf 9903254 9903254) (.lf 10620670 11613660))) (.lf 16057978 16057978)) (.spT (.spC (.spT (.lf 9887616 9887616) (.lf 10610318 11603742)) (.spT (.lf 9872045 9872045) (.lf 10594761 11582998))) (.lf 16030861 16030861))) (.spC (.spT (.lf 20975481 20975481) (.lf 22334945 24482500)) (.spT (.lf 20951693 20951693) (.lf 22313134 24460688)))) (.spT (.spC (.spT (.spC (.spT (.lf 9856540 9856540) (.lf 10584437 11569658)) (.spT (.lf 9841101 9841101) (.lf 10568910 11548955))) (.lf 16004004 16004004)) (.spT (.spC (.spT (.lf 9825728 9825728) (.lf 10553420 11536685)) (.spT (.lf 9810419 9810419) (.lf 10543084 11521180))) (.lf 15977401 15977401))) (.spC (.spT (.lf 20928157 20928157) (.lf 22302228 24431424)) (.spT (.lf 20904869 20904869) (.lf 22280470 24420545)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩) (by decide +kernel) c4_B1b_sub_36_p0 c4_B1b_sub_36_p1) c4_B1b_sub_36_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩) (by decide +kernel) c4_B1b_sub_36_p3 c4_B1b_sub_36_p4) c4_B1b_sub_36_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩) (by decide +kernel) c4_B1b_sub_36_p6 c4_B1b_sub_36_p7) c4_B1b_sub_36_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩) (by decide +kernel) c4_B1b_sub_36_p9 c4_B1b_sub_36_p10) c4_B1b_sub_36_p11)))

private theorem c4_B1b_sub_37_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9795176 9795176) (.lf 10524070 11503268)) (.spT (.lf 9779997 9779997) (.lf 10513808 11487874))) (.lf 15951050 15951050)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_37_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9764882 9764882) (.lf 10498474 11471842)) (.spT (.lf 9749831 9749831) (.lf 10488231 11456479))) (.lf 15924948 15924948)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_37_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20881828 20881828) (.lf 22262092 24379334)) (.spT (.lf 20859028 20859028) (.lf 22240330 24368453))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_37_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9734842 9734842) (.lf 10467353 11442085)) (.spT (.lf 9719917 9719917) (.lf 10457131 11421641))) (.lf 15899092 15899092)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_37_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9705053 9705053) (.lf 10446849 11411809)) (.spT (.lf 9690252 9690252) (.lf 10431546 11396506))) (.lf 15873478 15873478)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_37_p5 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20836468 20836468) (.lf 22226056 24340444)) (.spT (.lf 20814144 20814144) (.lf 22204414 24318802))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_37_p6 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9675512 9675512) (.lf 10416754 11378615)) (.spT (.lf 9660834 9660834) (.lf 10401488 11363349))) (.lf 15848103 15848103)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_37_p7 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9646216 9646216) (.lf 10391449 11349177)) (.spT (.lf 9631659 9631659) (.lf 10376212 11333940))) (.lf 15822965 15822965)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_37_p8 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20792053 20792053) (.lf 22178460 24298240)) (.spT (.lf 20770193 20770193) (.lf 22156738 24276518))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_37_p9 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9617162 9617162) (.lf 10366542 11321766)) (.spT (.lf 9602724 9602724) (.lf 10351364 11306588))) (.lf 15798060 15798060)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_37_p10 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9588346 9588346) (.lf 10336294 11291953)) (.spT (.lf 9574026 9574026) (.lf 10326195 11276805))) (.lf 15773385 15773385)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_37_p11 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20748559 20748559) (.lf 22146036 24256137)) (.spT (.lf 20727150 20727150) (.lf 22124366 24234468))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_37 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9795176 9795176) (.lf 10524070 11503268)) (.spT (.lf 9779997 9779997) (.lf 10513808 11487874))) (.lf 15951050 15951050)) (.spT (.spC (.spT (.lf 9764882 9764882) (.lf 10498474 11471842)) (.spT (.lf 9749831 9749831) (.lf 10488231 11456479))) (.lf 15924948 15924948))) (.spC (.spT (.lf 20881828 20881828) (.lf 22262092 24379334)) (.spT (.lf 20859028 20859028) (.lf 22240330 24368453)))) (.spT (.spC (.spT (.spC (.spT (.lf 9734842 9734842) (.lf 10467353 11442085)) (.spT (.lf 9719917 9719917) (.lf 10457131 11421641))) (.lf 15899092 15899092)) (.spT (.spC (.spT (.lf 9705053 9705053) (.lf 10446849 11411809)) (.spT (.lf 9690252 9690252) (.lf 10431546 11396506))) (.lf 15873478 15873478))) (.spC (.spT (.lf 20836468 20836468) (.lf 22226056 24340444)) (.spT (.lf 20814144 20814144) (.lf 22204414 24318802))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9675512 9675512) (.lf 10416754 11378615)) (.spT (.lf 9660834 9660834) (.lf 10401488 11363349))) (.lf 15848103 15848103)) (.spT (.spC (.spT (.lf 9646216 9646216) (.lf 10391449 11349177)) (.spT (.lf 9631659 9631659) (.lf 10376212 11333940))) (.lf 15822965 15822965))) (.spC (.spT (.lf 20792053 20792053) (.lf 22178460 24298240)) (.spT (.lf 20770193 20770193) (.lf 22156738 24276518)))) (.spT (.spC (.spT (.spC (.spT (.lf 9617162 9617162) (.lf 10366542 11321766)) (.spT (.lf 9602724 9602724) (.lf 10351364 11306588))) (.lf 15798060 15798060)) (.spT (.spC (.spT (.lf 9588346 9588346) (.lf 10336294 11291953)) (.spT (.lf 9574026 9574026) (.lf 10326195 11276805))) (.lf 15773385 15773385))) (.spC (.spT (.lf 20748559 20748559) (.lf 22146036 24256137)) (.spT (.lf 20727150 20727150) (.lf 22124366 24234468)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩) (by decide +kernel) c4_B1b_sub_37_p0 c4_B1b_sub_37_p1) c4_B1b_sub_37_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩) (by decide +kernel) c4_B1b_sub_37_p3 c4_B1b_sub_37_p4) c4_B1b_sub_37_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩) (by decide +kernel) c4_B1b_sub_37_p6 c4_B1b_sub_37_p7) c4_B1b_sub_37_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩) (by decide +kernel) c4_B1b_sub_37_p9 c4_B1b_sub_37_p10) c4_B1b_sub_37_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10047081 10047081) (.lf 10755671 11765170)) (.spT (.lf 10030821 10030821) (.lf 10745188 11744204))) (.lf 16169098 16169098)) (.spT (.spC (.spT (.lf 10014631 10014631) (.lf 10724181 11733603)) (.spT (.lf 9998513 9998513) (.lf 10713718 11712678))) (.lf 16140913 16140913))) (.spC (.spT (.lf 21073223 21073223) (.lf 22422378 24581139)) (.spT (.lf 21048392 21048392) (.lf 22389484 24559210)))) (.spT (.spC (.spT (.spC (.spT (.lf 9982464 9982464) (.lf 10693526 11697938)) (.spT (.lf 9966485 9966485) (.lf 10683083 11682274))) (.lf 16113000 16113000)) (.spT (.spC (.spT (.lf 9950575 9950575) (.lf 10667495 11662119)) (.spT (.lf 9934733 9934733) (.lf 10651876 11646500))) (.lf 16085356 16085356))) (.spC (.spT (.lf 21023827 21023827) (.lf 22378653 24529904)) (.spT (.lf 20999525 20999525) (.lf 22356778 24508028))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9918960 9918960) (.lf 10641454 11634444)) (.spT (.lf 9903254 9903254) (.lf 10620670 11613660))) (.lf 16057978 16057978)) (.spT (.spC (.spT (.lf 9887616 9887616) (.lf 10610318 11603742)) (.spT (.lf 9872045 9872045) (.lf 10594761 11582998))) (.lf 16030861 16030861))) (.spC (.spT (.lf 20975481 20975481) (.lf 22334945 24482500)) (.spT (.lf 20951693 20951693) (.lf 22313134 24460688)))) (.spT (.spC (.spT (.spC (.spT (.lf 9856540 9856540) (.lf 10584437 11569658)) (.spT (.lf 9841101 9841101) (.lf 10568910 11548955))) (.lf 16004004 16004004)) (.spT (.spC (.spT (.lf 9825728 9825728) (.lf 10553420 11536685)) (.spT (.lf 9810419 9810419) (.lf 10543084 11521180))) (.lf 15977401 15977401))) (.spC (.spT (.lf 20928157 20928157) (.lf 22302228 24431424)) (.spT (.lf 20904869 20904869) (.lf 22280470 24420545)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9795176 9795176) (.lf 10524070 11503268)) (.spT (.lf 9779997 9779997) (.lf 10513808 11487874))) (.lf 15951050 15951050)) (.spT (.spC (.spT (.lf 9764882 9764882) (.lf 10498474 11471842)) (.spT (.lf 9749831 9749831) (.lf 10488231 11456479))) (.lf 15924948 15924948))) (.spC (.spT (.lf 20881828 20881828) (.lf 22262092 24379334)) (.spT (.lf 20859028 20859028) (.lf 22240330 24368453)))) (.spT (.spC (.spT (.spC (.spT (.lf 9734842 9734842) (.lf 10467353 11442085)) (.spT (.lf 9719917 9719917) (.lf 10457131 11421641))) (.lf 15899092 15899092)) (.spT (.spC (.spT (.lf 9705053 9705053) (.lf 10446849 11411809)) (.spT (.lf 9690252 9690252) (.lf 10431546 11396506))) (.lf 15873478 15873478))) (.spC (.spT (.lf 20836468 20836468) (.lf 22226056 24340444)) (.spT (.lf 20814144 20814144) (.lf 22204414 24318802))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9675512 9675512) (.lf 10416754 11378615)) (.spT (.lf 9660834 9660834) (.lf 10401488 11363349))) (.lf 15848103 15848103)) (.spT (.spC (.spT (.lf 9646216 9646216) (.lf 10391449 11349177)) (.spT (.lf 9631659 9631659) (.lf 10376212 11333940))) (.lf 15822965 15822965))) (.spC (.spT (.lf 20792053 20792053) (.lf 22178460 24298240)) (.spT (.lf 20770193 20770193) (.lf 22156738 24276518)))) (.spT (.spC (.spT (.spC (.spT (.lf 9617162 9617162) (.lf 10366542 11321766)) (.spT (.lf 9602724 9602724) (.lf 10351364 11306588))) (.lf 15798060 15798060)) (.spT (.spC (.spT (.lf 9588346 9588346) (.lf 10336294 11291953)) (.spT (.lf 9574026 9574026) (.lf 10326195 11276805))) (.lf 15773385 15773385))) (.spC (.spT (.lf 20748559 20748559) (.lf 22146036 24256137)) (.spT (.lf 20727150 20727150) (.lf 22124366 24234468)))))) = true) :=
  ⟨c4_B1b_sub_36, c4_B1b_sub_37⟩
