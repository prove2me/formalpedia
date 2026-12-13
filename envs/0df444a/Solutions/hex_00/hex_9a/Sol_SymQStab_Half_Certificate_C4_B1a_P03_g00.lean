-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:32:21.677952+00:00
-- url     : https://prove2.me/submissions/e48ae167-50cb-47f5-b322-18c3881cac5e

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

private theorem c4_B1a_sub_56_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12208748 12208748) (.lf 13118816 13897243)) (.spT (.lf 12184202 12184202) (.lf 13093268 13871695))) (.lf 18738609 18738609)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_56_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12159792 12159792) (.lf 13074126 13851772)) (.spT (.lf 12135516 12135516) (.lf 13055021 13826299))) (.lf 18696672 18696672)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_56_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23972330 23972330) (.lf 25775146 27373448)) (.spT (.lf 23935900 23935900) (.lf 25737371 27335673))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_56_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12111372 12111372) (.lf 13029523 13800063)) (.spT (.lf 12087361 12087361) (.lf 13004124 13774664))) (.lf 18655252 18655252)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_56_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12063481 12063481) (.lf 12985075 13751139)) (.spT (.lf 12039730 12039730) (.lf 12959739 13725802))) (.lf 18614342 18614342)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_56_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23899974 23899974) (.lf 25712285 27311735)) (.spT (.lf 23864544 23864544) (.lf 25674658 27261565))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_56_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12016109 12016109) (.lf 12938799 13703939)) (.spT (.lf 11992614 11992614) (.lf 12913528 13678668))) (.lf 18573933 18573933)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_56_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11969247 11969247) (.lf 12888368 13653965)) (.spT (.lf 11946005 11946005) (.lf 12875770 13635067))) (.lf 18534016 18534016)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_56_p8 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23829602 23829602) (.lf 25652217 27227986)) (.spT (.lf 23795141 23795141) (.lf 25627178 27202947))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_56_p9 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11922888 11922888) (.lf 12852778 13605938)) (.spT (.lf 11899895 11899895) (.lf 12840214 13587093))) (.lf 18494585 18494585)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_56_p10 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11877024 11877024) (.lf 12815160 13559896)) (.spT (.lf 11854275 11854275) (.lf 12790082 13547356))) (.lf 18455630 18455630)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_56_p11 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23761152 23761152) (.lf 25592178 27166828)) (.spT (.lf 23727627 23727627) (.lf 25567185 27129339))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_56 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12208748 12208748) (.lf 13118816 13897243)) (.spT (.lf 12184202 12184202) (.lf 13093268 13871695))) (.lf 18738609 18738609)) (.spT (.spC (.spT (.lf 12159792 12159792) (.lf 13074126 13851772)) (.spT (.lf 12135516 12135516) (.lf 13055021 13826299))) (.lf 18696672 18696672))) (.spC (.spT (.lf 23972330 23972330) (.lf 25775146 27373448)) (.spT (.lf 23935900 23935900) (.lf 25737371 27335673)))) (.spT (.spC (.spT (.spC (.spT (.lf 12111372 12111372) (.lf 13029523 13800063)) (.spT (.lf 12087361 12087361) (.lf 13004124 13774664))) (.lf 18655252 18655252)) (.spT (.spC (.spT (.lf 12063481 12063481) (.lf 12985075 13751139)) (.spT (.lf 12039730 12039730) (.lf 12959739 13725802))) (.lf 18614342 18614342))) (.spC (.spT (.lf 23899974 23899974) (.lf 25712285 27311735)) (.spT (.lf 23864544 23864544) (.lf 25674658 27261565))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12016109 12016109) (.lf 12938799 13703939)) (.spT (.lf 11992614 11992614) (.lf 12913528 13678668))) (.lf 18573933 18573933)) (.spT (.spC (.spT (.lf 11969247 11969247) (.lf 12888368 13653965)) (.spT (.lf 11946005 11946005) (.lf 12875770 13635067))) (.lf 18534016 18534016))) (.spC (.spT (.lf 23829602 23829602) (.lf 25652217 27227986)) (.spT (.lf 23795141 23795141) (.lf 25627178 27202947)))) (.spT (.spC (.spT (.spC (.spT (.lf 11922888 11922888) (.lf 12852778 13605938)) (.spT (.lf 11899895 11899895) (.lf 12840214 13587093))) (.lf 18494585 18494585)) (.spT (.spC (.spT (.lf 11877024 11877024) (.lf 12815160 13559896)) (.spT (.lf 11854275 11854275) (.lf 12790082 13547356))) (.lf 18455630 18455630))) (.spC (.spT (.lf 23761152 23761152) (.lf 25592178 27166828)) (.spT (.lf 23727627 23727627) (.lf 25567185 27129339)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩) (by decide +kernel) c4_B1a_sub_56_p0 c4_B1a_sub_56_p1) c4_B1a_sub_56_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩) (by decide +kernel) c4_B1a_sub_56_p3 c4_B1a_sub_56_p4) c4_B1a_sub_56_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩) (by decide +kernel) c4_B1a_sub_56_p6 c4_B1a_sub_56_p7) c4_B1a_sub_56_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩) (by decide +kernel) c4_B1a_sub_56_p9 c4_B1a_sub_56_p10) c4_B1a_sub_56_p11)))

private theorem c4_B1a_sub_57_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11831646 11831646) (.lf 12765651 13521874)) (.spT (.lf 11809138 11809138) (.lf 12746988 13490769))) (.lf 18417144 18417144)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_57_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11786748 11786748) (.lf 12722119 13471252)) (.spT (.lf 11764476 11764476) (.lf 12703501 13446429))) (.lf 18379121 18379121)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_57_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23694558 23694558) (.lf 25529765 27098429)) (.spT (.lf 23661940 23661940) (.lf 25517306 27073510))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_57_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11742320 11742320) (.lf 12686944 13425215)) (.spT (.lf 11720281 11720281) (.lf 12662189 13400460))) (.lf 18341551 18341551)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_57_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11698357 11698357) (.lf 12643659 13379746)) (.spT (.lf 11676548 11676548) (.lf 12625129 13361216))) (.lf 18304429 18304429)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_57_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23629763 23629763) (.lf 25472360 27037437)) (.spT (.lf 23598022 23598022) (.lf 25447448 27000069))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_57_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11654851 11654851) (.lf 12604525 13339459)) (.spT (.lf 11633267 11633267) (.lf 12579883 13314817))) (.lf 18267747 18267747)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_57_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11611795 11611795) (.lf 12561521 13290683)) (.spT (.lf 11590433 11590433) (.lf 12549230 13272246))) (.lf 18231498 18231498)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_57_p8 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23566709 23566709) (.lf 25422797 26976919)) (.spT (.lf 23535817 23535817) (.lf 25410378 26939661))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_57_p9 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11569181 11569181) (.lf 12525924 13251325)) (.spT (.lf 11548038 11548038) (.lf 12501459 13226861))) (.lf 18195676 18195676)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_57_p10 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11527004 11527004) (.lf 12484224 13208613)) (.spT (.lf 11506076 11506076) (.lf 12459865 13184254))) (.lf 18160274 18160274)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_57_p11 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23505340 23505340) (.lf 25365247 26898656)) (.spT (.lf 23475271 23475271) (.lf 25340404 26873812))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_57 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11831646 11831646) (.lf 12765651 13521874)) (.spT (.lf 11809138 11809138) (.lf 12746988 13490769))) (.lf 18417144 18417144)) (.spT (.spC (.spT (.lf 11786748 11786748) (.lf 12722119 13471252)) (.spT (.lf 11764476 11764476) (.lf 12703501 13446429))) (.lf 18379121 18379121))) (.spC (.spT (.lf 23694558 23694558) (.lf 25529765 27098429)) (.spT (.lf 23661940 23661940) (.lf 25517306 27073510)))) (.spT (.spC (.spT (.spC (.spT (.lf 11742320 11742320) (.lf 12686944 13425215)) (.spT (.lf 11720281 11720281) (.lf 12662189 13400460))) (.lf 18341551 18341551)) (.spT (.spC (.spT (.lf 11698357 11698357) (.lf 12643659 13379746)) (.spT (.lf 11676548 11676548) (.lf 12625129 13361216))) (.lf 18304429 18304429))) (.spC (.spT (.lf 23629763 23629763) (.lf 25472360 27037437)) (.spT (.lf 23598022 23598022) (.lf 25447448 27000069))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11654851 11654851) (.lf 12604525 13339459)) (.spT (.lf 11633267 11633267) (.lf 12579883 13314817))) (.lf 18267747 18267747)) (.spT (.spC (.spT (.lf 11611795 11611795) (.lf 12561521 13290683)) (.spT (.lf 11590433 11590433) (.lf 12549230 13272246))) (.lf 18231498 18231498))) (.spC (.spT (.lf 23566709 23566709) (.lf 25422797 26976919)) (.spT (.lf 23535817 23535817) (.lf 25410378 26939661)))) (.spT (.spC (.spT (.spC (.spT (.lf 11569181 11569181) (.lf 12525924 13251325)) (.spT (.lf 11548038 11548038) (.lf 12501459 13226861))) (.lf 18195676 18195676)) (.spT (.spC (.spT (.lf 11527004 11527004) (.lf 12484224 13208613)) (.spT (.lf 11506076 11506076) (.lf 12459865 13184254))) (.lf 18160274 18160274))) (.spC (.spT (.lf 23505340 23505340) (.lf 25365247 26898656)) (.spT (.lf 23475271 23475271) (.lf 25340404 26873812)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩) (by decide +kernel) c4_B1a_sub_57_p0 c4_B1a_sub_57_p1) c4_B1a_sub_57_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩) (by decide +kernel) c4_B1a_sub_57_p3 c4_B1a_sub_57_p4) c4_B1a_sub_57_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩) (by decide +kernel) c4_B1a_sub_57_p6 c4_B1a_sub_57_p7) c4_B1a_sub_57_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩) (by decide +kernel) c4_B1a_sub_57_p9 c4_B1a_sub_57_p10) c4_B1a_sub_57_p11)))

private theorem c4_B1a_sub_58_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11485256 11485256) (.lf 12446371 13168932)) (.spT (.lf 11464541 11464541) (.lf 12422085 13144646))) (.lf 18125285 18125285)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_58_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11443931 11443931) (.lf 12410031 13126904)) (.spT (.lf 11423425 11423425) (.lf 12385805 13102678))) (.lf 18090703 18090703)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_58_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23445605 23445605) (.lf 25310124 26846481)) (.spT (.lf 23416333 23416333) (.lf 25285359 26821715))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_58_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11403022 11403022) (.lf 12367682 13080724)) (.spT (.lf 11382722 11382722) (.lf 12355593 13062590))) (.lf 18056522 18056522)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_58_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11362524 11362524) (.lf 12331516 13043686)) (.spT (.lf 11342427 11342427) (.lf 12313426 13025596))) (.lf 18022736 18022736)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_58_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23387452 23387452) (.lf 25273157 26801216)) (.spT (.lf 23358954 23358954) (.lf 25248464 26764176))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_58_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11322430 11322430) (.lf 12295480 13003138)) (.spT (.lf 11302532 11302532) (.lf 12283449 12985092))) (.lf 17989338 17989338)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_58_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11282734 11282734) (.lf 12255399 12957382)) (.spT (.lf 11263033 11263033) (.lf 12237482 12939465))) (.lf 17956324 17956324)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_58_p8 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23330834 23330834) (.lf 25223934 26738558)) (.spT (.lf 23303085 23303085) (.lf 25199325 26713949))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_58_p9 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11243430 11243430) (.lf 12226610 12922532)) (.spT (.lf 11223924 11223924) (.lf 12202776 12904657))) (.lf 17923686 17923686)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_58_p10 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11204513 11204513) (.lf 12190918 12879950)) (.spT (.lf 11185198 11185198) (.lf 12167130 12862109))) (.lf 17891421 17891421)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_58_p11 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23275704 23275704) (.lf 25166681 26680558)) (.spT (.lf 23248682 23248682) (.lf 25166681 26655933))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_58 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11485256 11485256) (.lf 12446371 13168932)) (.spT (.lf 11464541 11464541) (.lf 12422085 13144646))) (.lf 18125285 18125285)) (.spT (.spC (.spT (.lf 11443931 11443931) (.lf 12410031 13126904)) (.spT (.lf 11423425 11423425) (.lf 12385805 13102678))) (.lf 18090703 18090703))) (.spC (.spT (.lf 23445605 23445605) (.lf 25310124 26846481)) (.spT (.lf 23416333 23416333) (.lf 25285359 26821715)))) (.spT (.spC (.spT (.spC (.spT (.lf 11403022 11403022) (.lf 12367682 13080724)) (.spT (.lf 11382722 11382722) (.lf 12355593 13062590))) (.lf 18056522 18056522)) (.spT (.spC (.spT (.lf 11362524 11362524) (.lf 12331516 13043686)) (.spT (.lf 11342427 11342427) (.lf 12313426 13025596))) (.lf 18022736 18022736))) (.spC (.spT (.lf 23387452 23387452) (.lf 25273157 26801216)) (.spT (.lf 23358954 23358954) (.lf 25248464 26764176))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11322430 11322430) (.lf 12295480 13003138)) (.spT (.lf 11302532 11302532) (.lf 12283449 12985092))) (.lf 17989338 17989338)) (.spT (.spC (.spT (.lf 11282734 11282734) (.lf 12255399 12957382)) (.spT (.lf 11263033 11263033) (.lf 12237482 12939465))) (.lf 17956324 17956324))) (.spC (.spT (.lf 23330834 23330834) (.lf 25223934 26738558)) (.spT (.lf 23303085 23303085) (.lf 25199325 26713949)))) (.spT (.spC (.spT (.spC (.spT (.lf 11243430 11243430) (.lf 12226610 12922532)) (.spT (.lf 11223924 11223924) (.lf 12202776 12904657))) (.lf 17923686 17923686)) (.spT (.spC (.spT (.lf 11204513 11204513) (.lf 12190918 12879950)) (.spT (.lf 11185198 11185198) (.lf 12167130 12862109))) (.lf 17891421 17891421))) (.spC (.spT (.lf 23275704 23275704) (.lf 25166681 26680558)) (.spT (.lf 23248682 23248682) (.lf 25166681 26655933)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩) (by decide +kernel) c4_B1a_sub_58_p0 c4_B1a_sub_58_p1) c4_B1a_sub_58_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩) (by decide +kernel) c4_B1a_sub_58_p3 c4_B1a_sub_58_p4) c4_B1a_sub_58_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩) (by decide +kernel) c4_B1a_sub_58_p6 c4_B1a_sub_58_p7) c4_B1a_sub_58_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩) (by decide +kernel) c4_B1a_sub_58_p9 c4_B1a_sub_58_p10) c4_B1a_sub_58_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12208748 12208748) (.lf 13118816 13897243)) (.spT (.lf 12184202 12184202) (.lf 13093268 13871695))) (.lf 18738609 18738609)) (.spT (.spC (.spT (.lf 12159792 12159792) (.lf 13074126 13851772)) (.spT (.lf 12135516 12135516) (.lf 13055021 13826299))) (.lf 18696672 18696672))) (.spC (.spT (.lf 23972330 23972330) (.lf 25775146 27373448)) (.spT (.lf 23935900 23935900) (.lf 25737371 27335673)))) (.spT (.spC (.spT (.spC (.spT (.lf 12111372 12111372) (.lf 13029523 13800063)) (.spT (.lf 12087361 12087361) (.lf 13004124 13774664))) (.lf 18655252 18655252)) (.spT (.spC (.spT (.lf 12063481 12063481) (.lf 12985075 13751139)) (.spT (.lf 12039730 12039730) (.lf 12959739 13725802))) (.lf 18614342 18614342))) (.spC (.spT (.lf 23899974 23899974) (.lf 25712285 27311735)) (.spT (.lf 23864544 23864544) (.lf 25674658 27261565))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12016109 12016109) (.lf 12938799 13703939)) (.spT (.lf 11992614 11992614) (.lf 12913528 13678668))) (.lf 18573933 18573933)) (.spT (.spC (.spT (.lf 11969247 11969247) (.lf 12888368 13653965)) (.spT (.lf 11946005 11946005) (.lf 12875770 13635067))) (.lf 18534016 18534016))) (.spC (.spT (.lf 23829602 23829602) (.lf 25652217 27227986)) (.spT (.lf 23795141 23795141) (.lf 25627178 27202947)))) (.spT (.spC (.spT (.spC (.spT (.lf 11922888 11922888) (.lf 12852778 13605938)) (.spT (.lf 11899895 11899895) (.lf 12840214 13587093))) (.lf 18494585 18494585)) (.spT (.spC (.spT (.lf 11877024 11877024) (.lf 12815160 13559896)) (.spT (.lf 11854275 11854275) (.lf 12790082 13547356))) (.lf 18455630 18455630))) (.spC (.spT (.lf 23761152 23761152) (.lf 25592178 27166828)) (.spT (.lf 23727627 23727627) (.lf 25567185 27129339)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11831646 11831646) (.lf 12765651 13521874)) (.spT (.lf 11809138 11809138) (.lf 12746988 13490769))) (.lf 18417144 18417144)) (.spT (.spC (.spT (.lf 11786748 11786748) (.lf 12722119 13471252)) (.spT (.lf 11764476 11764476) (.lf 12703501 13446429))) (.lf 18379121 18379121))) (.spC (.spT (.lf 23694558 23694558) (.lf 25529765 27098429)) (.spT (.lf 23661940 23661940) (.lf 25517306 27073510)))) (.spT (.spC (.spT (.spC (.spT (.lf 11742320 11742320) (.lf 12686944 13425215)) (.spT (.lf 11720281 11720281) (.lf 12662189 13400460))) (.lf 18341551 18341551)) (.spT (.spC (.spT (.lf 11698357 11698357) (.lf 12643659 13379746)) (.spT (.lf 11676548 11676548) (.lf 12625129 13361216))) (.lf 18304429 18304429))) (.spC (.spT (.lf 23629763 23629763) (.lf 25472360 27037437)) (.spT (.lf 23598022 23598022) (.lf 25447448 27000069))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11654851 11654851) (.lf 12604525 13339459)) (.spT (.lf 11633267 11633267) (.lf 12579883 13314817))) (.lf 18267747 18267747)) (.spT (.spC (.spT (.lf 11611795 11611795) (.lf 12561521 13290683)) (.spT (.lf 11590433 11590433) (.lf 12549230 13272246))) (.lf 18231498 18231498))) (.spC (.spT (.lf 23566709 23566709) (.lf 25422797 26976919)) (.spT (.lf 23535817 23535817) (.lf 25410378 26939661)))) (.spT (.spC (.spT (.spC (.spT (.lf 11569181 11569181) (.lf 12525924 13251325)) (.spT (.lf 11548038 11548038) (.lf 12501459 13226861))) (.lf 18195676 18195676)) (.spT (.spC (.spT (.lf 11527004 11527004) (.lf 12484224 13208613)) (.spT (.lf 11506076 11506076) (.lf 12459865 13184254))) (.lf 18160274 18160274))) (.spC (.spT (.lf 23505340 23505340) (.lf 25365247 26898656)) (.spT (.lf 23475271 23475271) (.lf 25340404 26873812)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11485256 11485256) (.lf 12446371 13168932)) (.spT (.lf 11464541 11464541) (.lf 12422085 13144646))) (.lf 18125285 18125285)) (.spT (.spC (.spT (.lf 11443931 11443931) (.lf 12410031 13126904)) (.spT (.lf 11423425 11423425) (.lf 12385805 13102678))) (.lf 18090703 18090703))) (.spC (.spT (.lf 23445605 23445605) (.lf 25310124 26846481)) (.spT (.lf 23416333 23416333) (.lf 25285359 26821715)))) (.spT (.spC (.spT (.spC (.spT (.lf 11403022 11403022) (.lf 12367682 13080724)) (.spT (.lf 11382722 11382722) (.lf 12355593 13062590))) (.lf 18056522 18056522)) (.spT (.spC (.spT (.lf 11362524 11362524) (.lf 12331516 13043686)) (.spT (.lf 11342427 11342427) (.lf 12313426 13025596))) (.lf 18022736 18022736))) (.spC (.spT (.lf 23387452 23387452) (.lf 25273157 26801216)) (.spT (.lf 23358954 23358954) (.lf 25248464 26764176))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11322430 11322430) (.lf 12295480 13003138)) (.spT (.lf 11302532 11302532) (.lf 12283449 12985092))) (.lf 17989338 17989338)) (.spT (.spC (.spT (.lf 11282734 11282734) (.lf 12255399 12957382)) (.spT (.lf 11263033 11263033) (.lf 12237482 12939465))) (.lf 17956324 17956324))) (.spC (.spT (.lf 23330834 23330834) (.lf 25223934 26738558)) (.spT (.lf 23303085 23303085) (.lf 25199325 26713949)))) (.spT (.spC (.spT (.spC (.spT (.lf 11243430 11243430) (.lf 12226610 12922532)) (.spT (.lf 11223924 11223924) (.lf 12202776 12904657))) (.lf 17923686 17923686)) (.spT (.spC (.spT (.lf 11204513 11204513) (.lf 12190918 12879950)) (.spT (.lf 11185198 11185198) (.lf 12167130 12862109))) (.lf 17891421 17891421))) (.spC (.spT (.lf 23275704 23275704) (.lf 25166681 26680558)) (.spT (.lf 23248682 23248682) (.lf 25166681 26655933)))))) = true) :=
  ⟨c4_B1a_sub_56, c4_B1a_sub_57, c4_B1a_sub_58⟩
