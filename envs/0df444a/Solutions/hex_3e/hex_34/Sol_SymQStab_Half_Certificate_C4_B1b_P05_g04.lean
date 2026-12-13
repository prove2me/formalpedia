-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P05_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:50.496128+00:00
-- url     : https://prove2.me/submissions/bca9b204-7492-4cd3-a270-7593c826eaba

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

private theorem c4_B1b_sub_103_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13390820 13390820) (.lf 14137334 15088060)) (.spT (.lf 13378867 13378867) (.lf 14123542 15067371))) (.lf 19749132 19749132)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_103_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13366952 13366952) (.lf 14109695 15053577)) (.spT (.lf 13355074 13355074) (.lf 14102812 15046694))) (.lf 19726620 19726620)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_103_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24840567 24840567) (.lf 26385933 28180803)) (.spT (.lf 24819109 24819109) (.lf 26360140 28155011))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_103_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13343233 13343233) (.lf 14086528 15026352)) (.spT (.lf 13331429 13331429) (.lf 14079656 15019481))) (.lf 19704277 19704277)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_103_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13319662 13319662) (.lf 14072798 15010420)) (.spT (.lf 13307931 13307931) (.lf 14059069 14996691))) (.lf 19682100 19682100)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_103_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24797836 24797836) (.lf 26340677 28133647)) (.spT (.lf 24776747 24776747) (.lf 26315004 28107974))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_103_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13296236 13296236) (.lf 14047827 14983502)) (.spT (.lf 13284578 13284578) (.lf 14034109 14969783))) (.lf 19660090 19660090)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_103_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13272955 13272955) (.lf 14020363 14956200)) (.spT (.lf 13261369 13261369) (.lf 14013511 14942495))) (.lf 19638244 19638244)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_103_p8 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24755840 24755840) (.lf 26314904 28094411)) (.spT (.lf 24735113 24735113) (.lf 26289281 28068788))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_103_p9 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13249818 13249818) (.lf 14004261 14933198)) (.spT (.lf 13238303 13238303) (.lf 13997419 14919515))) (.lf 19616561 19616561)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_103_p10 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13226824 13226824) (.lf 13983763 14904836)) (.spT (.lf 13215379 13215379) (.lf 13976929 14898001))) (.lf 19595040 19595040)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_103_p11 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24714565 24714565) (.lf 26276394 28044968)) (.spT (.lf 24694195 24694195) (.lf 26250809 28019382))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_103 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13390820 13390820) (.lf 14137334 15088060)) (.spT (.lf 13378867 13378867) (.lf 14123542 15067371))) (.lf 19749132 19749132)) (.spT (.spC (.spT (.lf 13366952 13366952) (.lf 14109695 15053577)) (.spT (.lf 13355074 13355074) (.lf 14102812 15046694))) (.lf 19726620 19726620))) (.spC (.spT (.lf 24840567 24840567) (.lf 26385933 28180803)) (.spT (.lf 24819109 24819109) (.lf 26360140 28155011)))) (.spT (.spC (.spT (.spC (.spT (.lf 13343233 13343233) (.lf 14086528 15026352)) (.spT (.lf 13331429 13331429) (.lf 14079656 15019481))) (.lf 19704277 19704277)) (.spT (.spC (.spT (.lf 13319662 13319662) (.lf 14072798 15010420)) (.spT (.lf 13307931 13307931) (.lf 14059069 14996691))) (.lf 19682100 19682100))) (.spC (.spT (.lf 24797836 24797836) (.lf 26340677 28133647)) (.spT (.lf 24776747 24776747) (.lf 26315004 28107974))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13296236 13296236) (.lf 14047827 14983502)) (.spT (.lf 13284578 13284578) (.lf 14034109 14969783))) (.lf 19660090 19660090)) (.spT (.spC (.spT (.lf 13272955 13272955) (.lf 14020363 14956200)) (.spT (.lf 13261369 13261369) (.lf 14013511 14942495))) (.lf 19638244 19638244))) (.spC (.spT (.lf 24755840 24755840) (.lf 26314904 28094411)) (.spT (.lf 24735113 24735113) (.lf 26289281 28068788)))) (.spT (.spC (.spT (.spC (.spT (.lf 13249818 13249818) (.lf 14004261 14933198)) (.spT (.lf 13238303 13238303) (.lf 13997419 14919515))) (.lf 19616561 19616561)) (.spT (.spC (.spT (.lf 13226824 13226824) (.lf 13983763 14904836)) (.spT (.lf 13215379 13215379) (.lf 13976929 14898001))) (.lf 19595040 19595040))) (.spC (.spT (.lf 24714565 24714565) (.lf 26276394 28044968)) (.spT (.lf 24694195 24694195) (.lf 26250809 28019382)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩) (by decide +kernel) c4_B1b_sub_103_p0 c4_B1b_sub_103_p1) c4_B1b_sub_103_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩) (by decide +kernel) c4_B1b_sub_103_p3 c4_B1b_sub_103_p4) c4_B1b_sub_103_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩) (by decide +kernel) c4_B1b_sub_103_p6 c4_B1b_sub_103_p7) c4_B1b_sub_103_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩) (by decide +kernel) c4_B1b_sub_103_p9 c4_B1b_sub_103_p10) c4_B1b_sub_103_p11)))

private theorem c4_B1b_sub_104_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13203970 13203970) (.lf 13963396 14883040)) (.spT (.lf 13192596 13192596) (.lf 13949747 14869390))) (.lf 19573679 19573679)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_104_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13181257 13181257) (.lf 13942949 14862753)) (.spT (.lf 13169952 13169952) (.lf 13936131 14849117))) (.lf 19552478 19552478)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_104_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24674000 24674000) (.lf 26231986 27995693)) (.spT (.lf 24653980 24653980) (.lf 26219178 27982885))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_104_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13158682 13158682) (.lf 13922541 14835242)) (.spT (.lf 13147446 13147446) (.lf 13908925 14821626))) (.lf 19531434 19531434)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_104_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13136245 13136245) (.lf 13906074 14820551)) (.spT (.lf 13125078 13125078) (.lf 13892534 14800240))) (.lf 19510546 19510546)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_104_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24634133 24634133) (.lf 26206369 27956618)) (.spT (.lf 24614458 24614458) (.lf 26180802 27931051))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_104_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13113944 13113944) (.lf 13881782 14786171)) (.spT (.lf 13102845 13102845) (.lf 13868199 14779379))) (.lf 19489814 19489814)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_104_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13091779 13091779) (.lf 13858627 14758063)) (.spT (.lf 13080747 13080747) (.lf 13858627 14758063))) (.lf 19469236 19469236)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_104_p8 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24594953 24594953) (.lf 26167987 27920109)) (.spT (.lf 24575617 24575617) (.lf 26155222 27894579))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_104_p9 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13069749 13069749) (.lf 13838352 14736301)) (.spT (.lf 13058783 13058783) (.lf 13831608 14729557))) (.lf 19448810 19448810)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_104_p10 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13047851 13047851) (.lf 13818051 14716246)) (.spT (.lf 13036952 13036952) (.lf 13804584 14702779))) (.lf 19428536 19428536)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_104_p11 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24556448 24556448) (.lf 26129668 27870753)) (.spT (.lf 24537446 24537446) (.lf 26116928 27845273))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_104 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13203970 13203970) (.lf 13963396 14883040)) (.spT (.lf 13192596 13192596) (.lf 13949747 14869390))) (.lf 19573679 19573679)) (.spT (.spC (.spT (.lf 13181257 13181257) (.lf 13942949 14862753)) (.spT (.lf 13169952 13169952) (.lf 13936131 14849117))) (.lf 19552478 19552478))) (.spC (.spT (.lf 24674000 24674000) (.lf 26231986 27995693)) (.spT (.lf 24653980 24653980) (.lf 26219178 27982885)))) (.spT (.spC (.spT (.spC (.spT (.lf 13158682 13158682) (.lf 13922541 14835242)) (.spT (.lf 13147446 13147446) (.lf 13908925 14821626))) (.lf 19531434 19531434)) (.spT (.spC (.spT (.lf 13136245 13136245) (.lf 13906074 14820551)) (.spT (.lf 13125078 13125078) (.lf 13892534 14800240))) (.lf 19510546 19510546))) (.spC (.spT (.lf 24634133 24634133) (.lf 26206369 27956618)) (.spT (.lf 24614458 24614458) (.lf 26180802 27931051))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13113944 13113944) (.lf 13881782 14786171)) (.spT (.lf 13102845 13102845) (.lf 13868199 14779379))) (.lf 19489814 19489814)) (.spT (.spC (.spT (.lf 13091779 13091779) (.lf 13858627 14758063)) (.spT (.lf 13080747 13080747) (.lf 13858627 14758063))) (.lf 19469236 19469236))) (.spC (.spT (.lf 24594953 24594953) (.lf 26167987 27920109)) (.spT (.lf 24575617 24575617) (.lf 26155222 27894579)))) (.spT (.spC (.spT (.spC (.spT (.lf 13069749 13069749) (.lf 13838352 14736301)) (.spT (.lf 13058783 13058783) (.lf 13831608 14729557))) (.lf 19448810 19448810)) (.spT (.spC (.spT (.lf 13047851 13047851) (.lf 13818051 14716246)) (.spT (.lf 13036952 13036952) (.lf 13804584 14702779))) (.lf 19428536 19428536))) (.spC (.spT (.lf 24556448 24556448) (.lf 26129668 27870753)) (.spT (.lf 24537446 24537446) (.lf 26116928 27845273)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩) (by decide +kernel) c4_B1b_sub_104_p0 c4_B1b_sub_104_p1) c4_B1b_sub_104_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩) (by decide +kernel) c4_B1b_sub_104_p3 c4_B1b_sub_104_p4) c4_B1b_sub_104_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩) (by decide +kernel) c4_B1b_sub_104_p6 c4_B1b_sub_104_p7) c4_B1b_sub_104_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩) (by decide +kernel) c4_B1b_sub_104_p9 c4_B1b_sub_104_p10) c4_B1b_sub_104_p11)))

private theorem c4_B1b_sub_105_p0 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13026085 13026085) (.lf 13796581 14698514)) (.spT (.lf 13015252 13015252) (.lf 13796581 14685054))) (.lf 19408411 19408411)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_105_p1 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13004451 13004451) (.lf 13783102 14678539)) (.spT (.lf 12993682 12993682) (.lf 13776381 14665099))) (.lf 19388436 19388436)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_105_p2 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24518609 24518609) (.lf 26107460 27837760)) (.spT (.lf 24499935 24499935) (.lf 26081977 27812277))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_105_p3 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12982946 12982946) (.lf 13762944 14653679)) (.spT (.lf 12972242 12972242) (.lf 13749517 14640252))) (.lf 19368609 19368609)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_105_p4 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12961570 12961570) (.lf 13749497 14632468)) (.spT (.lf 12950930 12950930) (.lf 13736083 14619053))) (.lf 19348928 19348928)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_105_p5 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24481424 24481424) (.lf 26069254 27788723)) (.spT (.lf 24463073 24463073) (.lf 26056531 27776000))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_105_p6 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12940322 12940322) (.lf 13729363 14610827)) (.spT (.lf 12929746 12929746) (.lf 13715969 14597433))) (.lf 19329392 19329392)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_105_p7 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12919201 12919201) (.lf 13702561 14584184)) (.spT (.lf 12908687 12908687) (.lf 13689180 14570803))) (.lf 19310001 19310001)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_105_p8 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24444882 24444882) (.lf 26046871 27755392)) (.spT (.lf 24426850 24426850) (.lf 26021435 27729956))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_105_p9 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12898205 12898205) (.lf 13687755 14562128)) (.spT (.lf 12887754 12887754) (.lf 13674388 14548761))) (.lf 19290753 19290753)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_105_p10 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12877335 12877335) (.lf 13661047 14541055)) (.spT (.lf 12866946 12866946) (.lf 13661047 14527701))) (.lf 19271647 19271647)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_105_p11 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24408975 24408975) (.lf 26008754 27716774)) (.spT (.lf 24391256 24391256) (.lf 25996054 27691374))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_105 :
    evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13026085 13026085) (.lf 13796581 14698514)) (.spT (.lf 13015252 13015252) (.lf 13796581 14685054))) (.lf 19408411 19408411)) (.spT (.spC (.spT (.lf 13004451 13004451) (.lf 13783102 14678539)) (.spT (.lf 12993682 12993682) (.lf 13776381 14665099))) (.lf 19388436 19388436))) (.spC (.spT (.lf 24518609 24518609) (.lf 26107460 27837760)) (.spT (.lf 24499935 24499935) (.lf 26081977 27812277)))) (.spT (.spC (.spT (.spC (.spT (.lf 12982946 12982946) (.lf 13762944 14653679)) (.spT (.lf 12972242 12972242) (.lf 13749517 14640252))) (.lf 19368609 19368609)) (.spT (.spC (.spT (.lf 12961570 12961570) (.lf 13749497 14632468)) (.spT (.lf 12950930 12950930) (.lf 13736083 14619053))) (.lf 19348928 19348928))) (.spC (.spT (.lf 24481424 24481424) (.lf 26069254 27788723)) (.spT (.lf 24463073 24463073) (.lf 26056531 27776000))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12940322 12940322) (.lf 13729363 14610827)) (.spT (.lf 12929746 12929746) (.lf 13715969 14597433))) (.lf 19329392 19329392)) (.spT (.spC (.spT (.lf 12919201 12919201) (.lf 13702561 14584184)) (.spT (.lf 12908687 12908687) (.lf 13689180 14570803))) (.lf 19310001 19310001))) (.spC (.spT (.lf 24444882 24444882) (.lf 26046871 27755392)) (.spT (.lf 24426850 24426850) (.lf 26021435 27729956)))) (.spT (.spC (.spT (.spC (.spT (.lf 12898205 12898205) (.lf 13687755 14562128)) (.spT (.lf 12887754 12887754) (.lf 13674388 14548761))) (.lf 19290753 19290753)) (.spT (.spC (.spT (.lf 12877335 12877335) (.lf 13661047 14541055)) (.spT (.lf 12866946 12866946) (.lf 13661047 14527701))) (.lf 19271647 19271647))) (.spC (.spT (.lf 24408975 24408975) (.lf 26008754 27716774)) (.spT (.lf 24391256 24391256) (.lf 25996054 27691374)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩) (by decide +kernel) c4_B1b_sub_105_p0 c4_B1b_sub_105_p1) c4_B1b_sub_105_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩) (by decide +kernel) c4_B1b_sub_105_p3 c4_B1b_sub_105_p4) c4_B1b_sub_105_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩) (by decide +kernel) c4_B1b_sub_105_p6 c4_B1b_sub_105_p7) c4_B1b_sub_105_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩) (by decide +kernel) c4_B1b_sub_105_p9 c4_B1b_sub_105_p10) c4_B1b_sub_105_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13390820 13390820) (.lf 14137334 15088060)) (.spT (.lf 13378867 13378867) (.lf 14123542 15067371))) (.lf 19749132 19749132)) (.spT (.spC (.spT (.lf 13366952 13366952) (.lf 14109695 15053577)) (.spT (.lf 13355074 13355074) (.lf 14102812 15046694))) (.lf 19726620 19726620))) (.spC (.spT (.lf 24840567 24840567) (.lf 26385933 28180803)) (.spT (.lf 24819109 24819109) (.lf 26360140 28155011)))) (.spT (.spC (.spT (.spC (.spT (.lf 13343233 13343233) (.lf 14086528 15026352)) (.spT (.lf 13331429 13331429) (.lf 14079656 15019481))) (.lf 19704277 19704277)) (.spT (.spC (.spT (.lf 13319662 13319662) (.lf 14072798 15010420)) (.spT (.lf 13307931 13307931) (.lf 14059069 14996691))) (.lf 19682100 19682100))) (.spC (.spT (.lf 24797836 24797836) (.lf 26340677 28133647)) (.spT (.lf 24776747 24776747) (.lf 26315004 28107974))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13296236 13296236) (.lf 14047827 14983502)) (.spT (.lf 13284578 13284578) (.lf 14034109 14969783))) (.lf 19660090 19660090)) (.spT (.spC (.spT (.lf 13272955 13272955) (.lf 14020363 14956200)) (.spT (.lf 13261369 13261369) (.lf 14013511 14942495))) (.lf 19638244 19638244))) (.spC (.spT (.lf 24755840 24755840) (.lf 26314904 28094411)) (.spT (.lf 24735113 24735113) (.lf 26289281 28068788)))) (.spT (.spC (.spT (.spC (.spT (.lf 13249818 13249818) (.lf 14004261 14933198)) (.spT (.lf 13238303 13238303) (.lf 13997419 14919515))) (.lf 19616561 19616561)) (.spT (.spC (.spT (.lf 13226824 13226824) (.lf 13983763 14904836)) (.spT (.lf 13215379 13215379) (.lf 13976929 14898001))) (.lf 19595040 19595040))) (.spC (.spT (.lf 24714565 24714565) (.lf 26276394 28044968)) (.spT (.lf 24694195 24694195) (.lf 26250809 28019382)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13203970 13203970) (.lf 13963396 14883040)) (.spT (.lf 13192596 13192596) (.lf 13949747 14869390))) (.lf 19573679 19573679)) (.spT (.spC (.spT (.lf 13181257 13181257) (.lf 13942949 14862753)) (.spT (.lf 13169952 13169952) (.lf 13936131 14849117))) (.lf 19552478 19552478))) (.spC (.spT (.lf 24674000 24674000) (.lf 26231986 27995693)) (.spT (.lf 24653980 24653980) (.lf 26219178 27982885)))) (.spT (.spC (.spT (.spC (.spT (.lf 13158682 13158682) (.lf 13922541 14835242)) (.spT (.lf 13147446 13147446) (.lf 13908925 14821626))) (.lf 19531434 19531434)) (.spT (.spC (.spT (.lf 13136245 13136245) (.lf 13906074 14820551)) (.spT (.lf 13125078 13125078) (.lf 13892534 14800240))) (.lf 19510546 19510546))) (.spC (.spT (.lf 24634133 24634133) (.lf 26206369 27956618)) (.spT (.lf 24614458 24614458) (.lf 26180802 27931051))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13113944 13113944) (.lf 13881782 14786171)) (.spT (.lf 13102845 13102845) (.lf 13868199 14779379))) (.lf 19489814 19489814)) (.spT (.spC (.spT (.lf 13091779 13091779) (.lf 13858627 14758063)) (.spT (.lf 13080747 13080747) (.lf 13858627 14758063))) (.lf 19469236 19469236))) (.spC (.spT (.lf 24594953 24594953) (.lf 26167987 27920109)) (.spT (.lf 24575617 24575617) (.lf 26155222 27894579)))) (.spT (.spC (.spT (.spC (.spT (.lf 13069749 13069749) (.lf 13838352 14736301)) (.spT (.lf 13058783 13058783) (.lf 13831608 14729557))) (.lf 19448810 19448810)) (.spT (.spC (.spT (.lf 13047851 13047851) (.lf 13818051 14716246)) (.spT (.lf 13036952 13036952) (.lf 13804584 14702779))) (.lf 19428536 19428536))) (.spC (.spT (.lf 24556448 24556448) (.lf 26129668 27870753)) (.spT (.lf 24537446 24537446) (.lf 26116928 27845273)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13026085 13026085) (.lf 13796581 14698514)) (.spT (.lf 13015252 13015252) (.lf 13796581 14685054))) (.lf 19408411 19408411)) (.spT (.spC (.spT (.lf 13004451 13004451) (.lf 13783102 14678539)) (.spT (.lf 12993682 12993682) (.lf 13776381 14665099))) (.lf 19388436 19388436))) (.spC (.spT (.lf 24518609 24518609) (.lf 26107460 27837760)) (.spT (.lf 24499935 24499935) (.lf 26081977 27812277)))) (.spT (.spC (.spT (.spC (.spT (.lf 12982946 12982946) (.lf 13762944 14653679)) (.spT (.lf 12972242 12972242) (.lf 13749517 14640252))) (.lf 19368609 19368609)) (.spT (.spC (.spT (.lf 12961570 12961570) (.lf 13749497 14632468)) (.spT (.lf 12950930 12950930) (.lf 13736083 14619053))) (.lf 19348928 19348928))) (.spC (.spT (.lf 24481424 24481424) (.lf 26069254 27788723)) (.spT (.lf 24463073 24463073) (.lf 26056531 27776000))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12940322 12940322) (.lf 13729363 14610827)) (.spT (.lf 12929746 12929746) (.lf 13715969 14597433))) (.lf 19329392 19329392)) (.spT (.spC (.spT (.lf 12919201 12919201) (.lf 13702561 14584184)) (.spT (.lf 12908687 12908687) (.lf 13689180 14570803))) (.lf 19310001 19310001))) (.spC (.spT (.lf 24444882 24444882) (.lf 26046871 27755392)) (.spT (.lf 24426850 24426850) (.lf 26021435 27729956)))) (.spT (.spC (.spT (.spC (.spT (.lf 12898205 12898205) (.lf 13687755 14562128)) (.spT (.lf 12887754 12887754) (.lf 13674388 14548761))) (.lf 19290753 19290753)) (.spT (.spC (.spT (.lf 12877335 12877335) (.lf 13661047 14541055)) (.spT (.lf 12866946 12866946) (.lf 13661047 14527701))) (.lf 19271647 19271647))) (.spC (.spT (.lf 24408975 24408975) (.lf 26008754 27716774)) (.spT (.lf 24391256 24391256) (.lf 25996054 27691374)))))) = true) :=
  ⟨c4_B1b_sub_103, c4_B1b_sub_104, c4_B1b_sub_105⟩
