-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:16.750019+00:00
-- url     : https://prove2.me/submissions/c03b26cc-f75d-411f-927a-65bef7e14790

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

private theorem c4_B10_sub_50_p0 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9606099 15114938) (.lf 11710292 18316971)) (.spT (.lf 9577874 14987251) (.lf 11675884 18271093))) (.lf 15824439 24768588)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p1 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9563898 14937867) (.lf 11658848 18216918)) (.spT (.lf 9549820 14896928) (.lf 11641685 18171152))) (.lf 15785842 24652799)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p2 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9542102 14866209) (.lf 11632277 18137786)) (.spT (.lf 9523574 14816094) (.lf 11609690 18081319))) (.lf 15747426 24545270)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p3 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9500368 14773834) (.lf 11581401 18031103)) (.spT (.lf 9491127 14777134) (.lf 11570135 17986039))) (.lf 15709055 24445506)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p4 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9467980 14689727) (.lf 11541918 17935892)) (.spT (.lf 9458761 14692976) (.lf 11530680 17890938))) (.lf 15670744 24345890)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p5 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9440304 14660874) (.lf 11508181 17852596)) (.spT (.lf 9426503 14615066) (.lf 11491356 17802121))) (.lf 15640167 24238870)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p6 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9412701 14579950) (.lf 11474531 17762340)) (.spT (.lf 9394335 14496646) (.lf 11452142 17717561))) (.lf 15609649 24147347)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p7 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9385152 14497802) (.lf 11440947 17670878)) (.spT (.lf 9366839 14459346) (.lf 11418623 17626230))) (.lf 15563963 24048359)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p8 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9308829 14378636) (.lf 11402202 17585505)) (.spT (.lf 9295187 14344344) (.lf 11385492 17546514))) (.lf 15533988 23950705)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p9 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9277050 14309890) (.lf 11363276 17505812)) (.spT (.lf 9267972 14268543) (.lf 11352158 17461337))) (.lf 15503678 23859774)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p10 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9258948 14226674) (.lf 11341104 17416359)) (.spT (.lf 9240829 14199625) (.lf 11318910 17383068))) (.lf 15473427 23769021)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p11 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9231840 14157832) (.lf 11307900 17338178)) (.spT (.lf 9204714 14122875) (.lf 11274674 17293877))) (.lf 15443235 23678444)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p12 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9200290 14084806) (.lf 11269254 17254284)) (.spT (.lf 9186753 14056308) (.lf 11252674 17221123))) (.lf 15413101 23603110)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p13 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9168828 14016636) (.lf 11230717 17175275)) (.spT (.lf 9124958 13950702) (.lf 11230717 17153211))) (.lf 15383027 23512887)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p14 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9150937 13950624) (.lf 11208804 17103100)) (.spT (.lf 9132959 13907269) (.lf 11186783 17053552))) (.lf 15353011 23422840)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_50_p15 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9080454 13838333) (.lf 11175944 17025223)) (.spT (.lf 9071526 13808499) (.lf 11164955 16992256))) (.lf 19393240 29572938)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_50 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9606099 15114938) (.lf 11710292 18316971)) (.spT (.lf 9577874 14987251) (.lf 11675884 18271093))) (.lf 15824439 24768588)) (.spT (.spC (.spT (.lf 9563898 14937867) (.lf 11658848 18216918)) (.spT (.lf 9549820 14896928) (.lf 11641685 18171152))) (.lf 15785842 24652799))) (.spC (.spT (.spC (.spT (.lf 9542102 14866209) (.lf 11632277 18137786)) (.spT (.lf 9523574 14816094) (.lf 11609690 18081319))) (.lf 15747426 24545270)) (.spT (.spC (.spT (.lf 9500368 14773834) (.lf 11581401 18031103)) (.spT (.lf 9491127 14777134) (.lf 11570135 17986039))) (.lf 15709055 24445506)))) (.spC (.spC (.spT (.spC (.spT (.lf 9467980 14689727) (.lf 11541918 17935892)) (.spT (.lf 9458761 14692976) (.lf 11530680 17890938))) (.lf 15670744 24345890)) (.spT (.spC (.spT (.lf 9440304 14660874) (.lf 11508181 17852596)) (.spT (.lf 9426503 14615066) (.lf 11491356 17802121))) (.lf 15640167 24238870))) (.spC (.spT (.spC (.spT (.lf 9412701 14579950) (.lf 11474531 17762340)) (.spT (.lf 9394335 14496646) (.lf 11452142 17717561))) (.lf 15609649 24147347)) (.spT (.spC (.spT (.lf 9385152 14497802) (.lf 11440947 17670878)) (.spT (.lf 9366839 14459346) (.lf 11418623 17626230))) (.lf 15563963 24048359))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9308829 14378636) (.lf 11402202 17585505)) (.spT (.lf 9295187 14344344) (.lf 11385492 17546514))) (.lf 15533988 23950705)) (.spT (.spC (.spT (.lf 9277050 14309890) (.lf 11363276 17505812)) (.spT (.lf 9267972 14268543) (.lf 11352158 17461337))) (.lf 15503678 23859774))) (.spC (.spT (.spC (.spT (.lf 9258948 14226674) (.lf 11341104 17416359)) (.spT (.lf 9240829 14199625) (.lf 11318910 17383068))) (.lf 15473427 23769021)) (.spT (.spC (.spT (.lf 9231840 14157832) (.lf 11307900 17338178)) (.spT (.lf 9204714 14122875) (.lf 11274674 17293877))) (.lf 15443235 23678444)))) (.spC (.spC (.spT (.spC (.spT (.lf 9200290 14084806) (.lf 11269254 17254284)) (.spT (.lf 9186753 14056308) (.lf 11252674 17221123))) (.lf 15413101 23603110)) (.spT (.spC (.spT (.lf 9168828 14016636) (.lf 11230717 17175275)) (.spT (.lf 9124958 13950702) (.lf 11230717 17153211))) (.lf 15383027 23512887))) (.spC (.spT (.spC (.spT (.lf 9150937 13950624) (.lf 11208804 17103100)) (.spT (.lf 9132959 13907269) (.lf 11186783 17053552))) (.lf 15353011 23422840)) (.spT (.spC (.spT (.lf 9080454 13838333) (.lf 11175944 17025223)) (.spT (.lf 9071526 13808499) (.lf 11164955 16992256))) (.lf 19393240 29572938)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) c4_B10_sub_50_p0 c4_B10_sub_50_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) c4_B10_sub_50_p2 c4_B10_sub_50_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) c4_B10_sub_50_p4 c4_B10_sub_50_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) c4_B10_sub_50_p6 c4_B10_sub_50_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) c4_B10_sub_50_p8 c4_B10_sub_50_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) c4_B10_sub_50_p10 c4_B10_sub_50_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) c4_B10_sub_50_p12 c4_B10_sub_50_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) c4_B10_sub_50_p14 c4_B10_sub_50_p15))))

private theorem c4_B10_sub_51_p0 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 37677340 63500465) (.lf 37677340 63500465)) (.spC (.lf 36875694 61605666) (.lf 36875694 61605666))) (.spC (.spC (.lf 35870995 60106962) (.lf 35870995 60106962)) (.spC (.lf 34801763 58692817) (.lf 34801763 58692817)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_51_p1 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 34353808 57368096) (.lf 34353808 57368096)) (.spC (.lf 33921057 56169707) (.lf 33921057 56169707))) (.spC (.spC (.lf 33591391 55082130) (.lf 33591391 55082130)) (.spC (.lf 33297588 54135434) (.lf 33297588 54135434)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_51_p2 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33000767 53231875) (.lf 33000767 53231875)) (.spC (.lf 32808156 52461429) (.lf 32808156 52461429))) (.spC (.spC (.lf 32616292 51695845) (.lf 32616292 51695845)) (.spC (.lf 32425925 51061286) (.lf 32425925 51061286)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_51_p3 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 32270042 50405002) (.lf 32238528 50278947)) (.spC (.lf 32144232 49870313) (.spC (.lf 32112842 49713359) (.lf 32112842 49713359)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_51_p4 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 32065755 49462076) (.lf 32065755 49462076)) (.spC (.lf 32018829 49211807) (.lf 32018829 49211807))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_51_p5 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 31971980 48977598) (.lf 31956369 48915153)) (.spC (.lf 31925169 48743543) (.spT (.lf 27809815 42321097) (.lf 31925169 48681189)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_51 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 37677340 63500465) (.lf 37677340 63500465)) (.spC (.lf 36875694 61605666) (.lf 36875694 61605666))) (.spC (.spC (.lf 35870995 60106962) (.lf 35870995 60106962)) (.spC (.lf 34801763 58692817) (.lf 34801763 58692817)))) (.spC (.spC (.spC (.lf 34353808 57368096) (.lf 34353808 57368096)) (.spC (.lf 33921057 56169707) (.lf 33921057 56169707))) (.spC (.spC (.lf 33591391 55082130) (.lf 33591391 55082130)) (.spC (.lf 33297588 54135434) (.lf 33297588 54135434))))) (.spC (.spC (.spC (.spC (.lf 33000767 53231875) (.lf 33000767 53231875)) (.spC (.lf 32808156 52461429) (.lf 32808156 52461429))) (.spC (.spC (.lf 32616292 51695845) (.lf 32616292 51695845)) (.spC (.lf 32425925 51061286) (.lf 32425925 51061286)))) (.spC (.spC (.spC (.lf 32270042 50405002) (.lf 32238528 50278947)) (.spC (.lf 32144232 49870313) (.spC (.lf 32112842 49713359) (.lf 32112842 49713359)))) (.spC (.spC (.spC (.lf 32065755 49462076) (.lf 32065755 49462076)) (.spC (.lf 32018829 49211807) (.lf 32018829 49211807))) (.spC (.spC (.lf 31971980 48977598) (.lf 31956369 48915153)) (.spC (.lf 31925169 48743543) (.spT (.lf 27809815 42321097) (.lf 31925169 48681189)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B10_sub_51_p0 c4_B10_sub_51_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B10_sub_51_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B10_sub_51_p3 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B10_sub_51_p4 c4_B10_sub_51_p5))))

private theorem c4_B10_sub_52_p0 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 64199474 108500989) (.lf 63948695 107748651)) (.spC (.lf 63142948 105704303) (.spT (.lf 54174349 90469198) (.lf 62896296 105087673)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_52_p1 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 61662812 103500291) (.spT (.lf 52577483 88259595) (.lf 61181072 102837897))) (.spC (.lf 59943368 101247227) (.spT (.lf 51312606 86784572) (.lf 59709215 100778919)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_52_p2 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51083417 85638269) (.lf 59442521 99802307)) (.spT (.lf 50834715 85012217) (.lf 59153123 98876231))) (.spC (.spT (.lf 50636527 84201676) (.lf 58922504 98011637)) (.spT (.lf 50439114 83394075) (.lf 58692787 97150197)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_52_p3 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50240920 82641389) (.lf 58462162 96343458)) (.spT (.lf 50045049 81954059) (.lf 58234239 95602709))) (.spC (.spT (.lf 49899003 81483724) (.lf 58064295 94865730)) (.spT (.lf 49752958 80843114) (.lf 57894351 94185953)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_52_p4 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49456596 80050136) (.lf 57812276 93599889)) (.spT (.lf 49311986 79695105) (.lf 57643234 92980069))) (.spC (.spT (.lf 49416755 79335704) (.lf 57503134 92363757)) (.spT (.lf 49296168 78806215) (.lf 57362814 91802477)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_52_p5 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49224308 78324457) (.lf 57279195 91301774)) (.spT (.lf 49128261 77790957) (.lf 57167430 90742953))) (.spC (.spT (.lf 49080354 77357374) (.lf 57111685 90296740)) (.spT (.lf 49008494 76930352) (.lf 57028066 89850773)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_52_p6 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 48960679 76470679) (.lf 56972427 89378495)) (.spT (.lf 48912866 76066006) (.lf 56916790 88961216))) (.spC (.spT (.lf 48420918 75689507) (.lf 56861261 88572136)) (.spT (.lf 48373631 75313388) (.lf 56805732 88183436)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_52_p7 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 48373724 74953482) (.lf 56805841 87823556)) (.spT (.lf 48326484 74605467) (.lf 56750366 87462972))) (.spC (.spT (.lf 48326530 74273095) (.lf 56750420 87130612)) (.spT (.lf 48326530 73940573) (.lf 56750420 86798090)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_52 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 64199474 108500989) (.lf 63948695 107748651)) (.spC (.lf 63142948 105704303) (.spT (.lf 54174349 90469198) (.lf 62896296 105087673)))) (.spC (.spC (.lf 61662812 103500291) (.spT (.lf 52577483 88259595) (.lf 61181072 102837897))) (.spC (.lf 59943368 101247227) (.spT (.lf 51312606 86784572) (.lf 59709215 100778919))))) (.spC (.spC (.spC (.spT (.lf 51083417 85638269) (.lf 59442521 99802307)) (.spT (.lf 50834715 85012217) (.lf 59153123 98876231))) (.spC (.spT (.lf 50636527 84201676) (.lf 58922504 98011637)) (.spT (.lf 50439114 83394075) (.lf 58692787 97150197)))) (.spC (.spC (.spT (.lf 50240920 82641389) (.lf 58462162 96343458)) (.spT (.lf 50045049 81954059) (.lf 58234239 95602709))) (.spC (.spT (.lf 49899003 81483724) (.lf 58064295 94865730)) (.spT (.lf 49752958 80843114) (.lf 57894351 94185953)))))) (.spC (.spC (.spC (.spC (.spT (.lf 49456596 80050136) (.lf 57812276 93599889)) (.spT (.lf 49311986 79695105) (.lf 57643234 92980069))) (.spC (.spT (.lf 49416755 79335704) (.lf 57503134 92363757)) (.spT (.lf 49296168 78806215) (.lf 57362814 91802477)))) (.spC (.spC (.spT (.lf 49224308 78324457) (.lf 57279195 91301774)) (.spT (.lf 49128261 77790957) (.lf 57167430 90742953))) (.spC (.spT (.lf 49080354 77357374) (.lf 57111685 90296740)) (.spT (.lf 49008494 76930352) (.lf 57028066 89850773))))) (.spC (.spC (.spC (.spT (.lf 48960679 76470679) (.lf 56972427 89378495)) (.spT (.lf 48912866 76066006) (.lf 56916790 88961216))) (.spC (.spT (.lf 48420918 75689507) (.lf 56861261 88572136)) (.spT (.lf 48373631 75313388) (.lf 56805732 88183436)))) (.spC (.spC (.spT (.lf 48373724 74953482) (.lf 56805841 87823556)) (.spT (.lf 48326484 74605467) (.lf 56750366 87462972))) (.spC (.spT (.lf 48326530 74273095) (.lf 56750420 87130612)) (.spT (.lf 48326530 73940573) (.lf 56750420 86798090))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B10_sub_52_p0 c4_B10_sub_52_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B10_sub_52_p2 c4_B10_sub_52_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B10_sub_52_p4 c4_B10_sub_52_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B10_sub_52_p6 c4_B10_sub_52_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9606099 15114938) (.lf 11710292 18316971)) (.spT (.lf 9577874 14987251) (.lf 11675884 18271093))) (.lf 15824439 24768588)) (.spT (.spC (.spT (.lf 9563898 14937867) (.lf 11658848 18216918)) (.spT (.lf 9549820 14896928) (.lf 11641685 18171152))) (.lf 15785842 24652799))) (.spC (.spT (.spC (.spT (.lf 9542102 14866209) (.lf 11632277 18137786)) (.spT (.lf 9523574 14816094) (.lf 11609690 18081319))) (.lf 15747426 24545270)) (.spT (.spC (.spT (.lf 9500368 14773834) (.lf 11581401 18031103)) (.spT (.lf 9491127 14777134) (.lf 11570135 17986039))) (.lf 15709055 24445506)))) (.spC (.spC (.spT (.spC (.spT (.lf 9467980 14689727) (.lf 11541918 17935892)) (.spT (.lf 9458761 14692976) (.lf 11530680 17890938))) (.lf 15670744 24345890)) (.spT (.spC (.spT (.lf 9440304 14660874) (.lf 11508181 17852596)) (.spT (.lf 9426503 14615066) (.lf 11491356 17802121))) (.lf 15640167 24238870))) (.spC (.spT (.spC (.spT (.lf 9412701 14579950) (.lf 11474531 17762340)) (.spT (.lf 9394335 14496646) (.lf 11452142 17717561))) (.lf 15609649 24147347)) (.spT (.spC (.spT (.lf 9385152 14497802) (.lf 11440947 17670878)) (.spT (.lf 9366839 14459346) (.lf 11418623 17626230))) (.lf 15563963 24048359))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9308829 14378636) (.lf 11402202 17585505)) (.spT (.lf 9295187 14344344) (.lf 11385492 17546514))) (.lf 15533988 23950705)) (.spT (.spC (.spT (.lf 9277050 14309890) (.lf 11363276 17505812)) (.spT (.lf 9267972 14268543) (.lf 11352158 17461337))) (.lf 15503678 23859774))) (.spC (.spT (.spC (.spT (.lf 9258948 14226674) (.lf 11341104 17416359)) (.spT (.lf 9240829 14199625) (.lf 11318910 17383068))) (.lf 15473427 23769021)) (.spT (.spC (.spT (.lf 9231840 14157832) (.lf 11307900 17338178)) (.spT (.lf 9204714 14122875) (.lf 11274674 17293877))) (.lf 15443235 23678444)))) (.spC (.spC (.spT (.spC (.spT (.lf 9200290 14084806) (.lf 11269254 17254284)) (.spT (.lf 9186753 14056308) (.lf 11252674 17221123))) (.lf 15413101 23603110)) (.spT (.spC (.spT (.lf 9168828 14016636) (.lf 11230717 17175275)) (.spT (.lf 9124958 13950702) (.lf 11230717 17153211))) (.lf 15383027 23512887))) (.spC (.spT (.spC (.spT (.lf 9150937 13950624) (.lf 11208804 17103100)) (.spT (.lf 9132959 13907269) (.lf 11186783 17053552))) (.lf 15353011 23422840)) (.spT (.spC (.spT (.lf 9080454 13838333) (.lf 11175944 17025223)) (.spT (.lf 9071526 13808499) (.lf 11164955 16992256))) (.lf 19393240 29572938)))))) = true) ∧
    (evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 37677340 63500465) (.lf 37677340 63500465)) (.spC (.lf 36875694 61605666) (.lf 36875694 61605666))) (.spC (.spC (.lf 35870995 60106962) (.lf 35870995 60106962)) (.spC (.lf 34801763 58692817) (.lf 34801763 58692817)))) (.spC (.spC (.spC (.lf 34353808 57368096) (.lf 34353808 57368096)) (.spC (.lf 33921057 56169707) (.lf 33921057 56169707))) (.spC (.spC (.lf 33591391 55082130) (.lf 33591391 55082130)) (.spC (.lf 33297588 54135434) (.lf 33297588 54135434))))) (.spC (.spC (.spC (.spC (.lf 33000767 53231875) (.lf 33000767 53231875)) (.spC (.lf 32808156 52461429) (.lf 32808156 52461429))) (.spC (.spC (.lf 32616292 51695845) (.lf 32616292 51695845)) (.spC (.lf 32425925 51061286) (.lf 32425925 51061286)))) (.spC (.spC (.spC (.lf 32270042 50405002) (.lf 32238528 50278947)) (.spC (.lf 32144232 49870313) (.spC (.lf 32112842 49713359) (.lf 32112842 49713359)))) (.spC (.spC (.spC (.lf 32065755 49462076) (.lf 32065755 49462076)) (.spC (.lf 32018829 49211807) (.lf 32018829 49211807))) (.spC (.spC (.lf 31971980 48977598) (.lf 31956369 48915153)) (.spC (.lf 31925169 48743543) (.spT (.lf 27809815 42321097) (.lf 31925169 48681189)))))))) = true) ∧
    (evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 64199474 108500989) (.lf 63948695 107748651)) (.spC (.lf 63142948 105704303) (.spT (.lf 54174349 90469198) (.lf 62896296 105087673)))) (.spC (.spC (.lf 61662812 103500291) (.spT (.lf 52577483 88259595) (.lf 61181072 102837897))) (.spC (.lf 59943368 101247227) (.spT (.lf 51312606 86784572) (.lf 59709215 100778919))))) (.spC (.spC (.spC (.spT (.lf 51083417 85638269) (.lf 59442521 99802307)) (.spT (.lf 50834715 85012217) (.lf 59153123 98876231))) (.spC (.spT (.lf 50636527 84201676) (.lf 58922504 98011637)) (.spT (.lf 50439114 83394075) (.lf 58692787 97150197)))) (.spC (.spC (.spT (.lf 50240920 82641389) (.lf 58462162 96343458)) (.spT (.lf 50045049 81954059) (.lf 58234239 95602709))) (.spC (.spT (.lf 49899003 81483724) (.lf 58064295 94865730)) (.spT (.lf 49752958 80843114) (.lf 57894351 94185953)))))) (.spC (.spC (.spC (.spC (.spT (.lf 49456596 80050136) (.lf 57812276 93599889)) (.spT (.lf 49311986 79695105) (.lf 57643234 92980069))) (.spC (.spT (.lf 49416755 79335704) (.lf 57503134 92363757)) (.spT (.lf 49296168 78806215) (.lf 57362814 91802477)))) (.spC (.spC (.spT (.lf 49224308 78324457) (.lf 57279195 91301774)) (.spT (.lf 49128261 77790957) (.lf 57167430 90742953))) (.spC (.spT (.lf 49080354 77357374) (.lf 57111685 90296740)) (.spT (.lf 49008494 76930352) (.lf 57028066 89850773))))) (.spC (.spC (.spC (.spT (.lf 48960679 76470679) (.lf 56972427 89378495)) (.spT (.lf 48912866 76066006) (.lf 56916790 88961216))) (.spC (.spT (.lf 48420918 75689507) (.lf 56861261 88572136)) (.spT (.lf 48373631 75313388) (.lf 56805732 88183436)))) (.spC (.spC (.spT (.lf 48373724 74953482) (.lf 56805841 87823556)) (.spT (.lf 48326484 74605467) (.lf 56750366 87462972))) (.spC (.spT (.lf 48326530 74273095) (.lf 56750420 87130612)) (.spT (.lf 48326530 73940573) (.lf 56750420 86798090))))))) = true) :=
  ⟨c4_B10_sub_50, c4_B10_sub_51, c4_B10_sub_52⟩
