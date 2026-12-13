-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:26:23.917018+00:00
-- url     : https://prove2.me/submissions/941e703e-7f5a-4bf8-8532-16c4b9bb73f5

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_89_p0 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15721273 19093164) (.lf 18377379 22323563)) (.spT (.lf 15705950 19051534) (.lf 18359467 22278784))) (.lf 29087113 35283383)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p1 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15634174 19020096) (.lf 18359397 22247333)) (.spT (.lf 15682951 18980117) (.lf 18332582 22202641))) (.lf 29030357 35155051)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p2 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15603728 18868781) (.lf 18323644 22161310)) (.spT (.lf 15588519 18827342) (.lf 18305784 22116662))) (.lf 29002063 35056448)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p3 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15580893 18785500) (.lf 18296828 22073212)) (.spT (.lf 15565707 18753038) (.lf 18278995 22037545))) (.lf 28959621 34931645)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p4 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15558192 18850755) (.lf 18270170 21990940)) (.spT (.lf 15543028 18675604) (.lf 18252363 21955326))) (.lf 28917426 34738545)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p5 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15535423 18767482) (.lf 18243433 21903072)) (.spT (.lf 15520282 18610369) (.lf 18225652 21885291))) (.lf 28875108 34614241)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p6 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15512674 18582635) (.lf 18216718 21855951)) (.spT (.lf 15497554 18674739) (.lf 18198963 21802686))) (.lf 28832824 34604820)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p7 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15489961 18635540) (.lf 18190046 21761954)) (.spT (.lf 15474864 18603129) (.lf 18172317 21726496))) (.lf 28790609 34492157)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p8 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15467089 18569718) (.lf 18163187 21691516)) (.spT (.lf 15522895 18537355) (.lf 18145484 21656110))) (.lf 28748098 34379139)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p9 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15451999 18487424) (.lf 18145467 21606176)) (.spT (.lf 15436939 18455093) (.lf 18127781 21570805))) (.lf 28720051 34098491)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p10 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15429379 18427456) (.lf 18118904 21541643)) (.spT (.lf 15414341 18395172) (.lf 18101244 21506323))) (.lf 28678008 33998010)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p11 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15414319 18359919) (.lf 18101218 21471065)) (.spT (.lf 15399295 18327666) (.lf 18083576 21435780))) (.lf 28558773 33900661)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p12 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15391805 18291905) (.lf 18074780 21398508)) (.spT (.lf 15376803 18259699) (.lf 18057164 21363274))) (.lf 28608170 33789307)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p13 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15376759 18224331) (.lf 18057112 21327897)) (.spT (.lf 15369270 18190661) (.lf 18048317 21292715))) (.lf 28566284 33700555)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p14 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15361772 18156980) (.lf 18039512 21257522)) (.spT (.lf 15346800 18124838) (.lf 18021930 21222357))) (.lf 28552349 33606562)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_89_p15 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15339281 18088439) (.lf 18013100 21184441)) (.spT (.lf 15331805 18054835) (.lf 18004322 21149327))) (.lf 28510545 33506622)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_89 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15721273 19093164) (.lf 18377379 22323563)) (.spT (.lf 15705950 19051534) (.lf 18359467 22278784))) (.lf 29087113 35283383)) (.spT (.spC (.spT (.lf 15634174 19020096) (.lf 18359397 22247333)) (.spT (.lf 15682951 18980117) (.lf 18332582 22202641))) (.lf 29030357 35155051))) (.spC (.spT (.spC (.spT (.lf 15603728 18868781) (.lf 18323644 22161310)) (.spT (.lf 15588519 18827342) (.lf 18305784 22116662))) (.lf 29002063 35056448)) (.spT (.spC (.spT (.lf 15580893 18785500) (.lf 18296828 22073212)) (.spT (.lf 15565707 18753038) (.lf 18278995 22037545))) (.lf 28959621 34931645)))) (.spC (.spC (.spT (.spC (.spT (.lf 15558192 18850755) (.lf 18270170 21990940)) (.spT (.lf 15543028 18675604) (.lf 18252363 21955326))) (.lf 28917426 34738545)) (.spT (.spC (.spT (.lf 15535423 18767482) (.lf 18243433 21903072)) (.spT (.lf 15520282 18610369) (.lf 18225652 21885291))) (.lf 28875108 34614241))) (.spC (.spT (.spC (.spT (.lf 15512674 18582635) (.lf 18216718 21855951)) (.spT (.lf 15497554 18674739) (.lf 18198963 21802686))) (.lf 28832824 34604820)) (.spT (.spC (.spT (.lf 15489961 18635540) (.lf 18190046 21761954)) (.spT (.lf 15474864 18603129) (.lf 18172317 21726496))) (.lf 28790609 34492157))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15467089 18569718) (.lf 18163187 21691516)) (.spT (.lf 15522895 18537355) (.lf 18145484 21656110))) (.lf 28748098 34379139)) (.spT (.spC (.spT (.lf 15451999 18487424) (.lf 18145467 21606176)) (.spT (.lf 15436939 18455093) (.lf 18127781 21570805))) (.lf 28720051 34098491))) (.spC (.spT (.spC (.spT (.lf 15429379 18427456) (.lf 18118904 21541643)) (.spT (.lf 15414341 18395172) (.lf 18101244 21506323))) (.lf 28678008 33998010)) (.spT (.spC (.spT (.lf 15414319 18359919) (.lf 18101218 21471065)) (.spT (.lf 15399295 18327666) (.lf 18083576 21435780))) (.lf 28558773 33900661)))) (.spC (.spC (.spT (.spC (.spT (.lf 15391805 18291905) (.lf 18074780 21398508)) (.spT (.lf 15376803 18259699) (.lf 18057164 21363274))) (.lf 28608170 33789307)) (.spT (.spC (.spT (.lf 15376759 18224331) (.lf 18057112 21327897)) (.spT (.lf 15369270 18190661) (.lf 18048317 21292715))) (.lf 28566284 33700555))) (.spC (.spT (.spC (.spT (.lf 15361772 18156980) (.lf 18039512 21257522)) (.spT (.lf 15346800 18124838) (.lf 18021930 21222357))) (.lf 28552349 33606562)) (.spT (.spC (.spT (.lf 15339281 18088439) (.lf 18013100 21184441)) (.spT (.lf 15331805 18054835) (.lf 18004322 21149327))) (.lf 28510545 33506622)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) c4_B13_sub_89_p0 c4_B13_sub_89_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) c4_B13_sub_89_p2 c4_B13_sub_89_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) c4_B13_sub_89_p4 c4_B13_sub_89_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) c4_B13_sub_89_p6 c4_B13_sub_89_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) c4_B13_sub_89_p8 c4_B13_sub_89_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) c4_B13_sub_89_p10 c4_B13_sub_89_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) c4_B13_sub_89_p12 c4_B13_sub_89_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) c4_B13_sub_89_p14 c4_B13_sub_89_p15))))

private theorem c4_B13_sub_90_p0 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15324704 18033786) (.lf 17995983 21126845)) (.spT (.lf 15317236 17991443) (.lf 17987213 21082996))) (.lf 28483453 33411008)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p1 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15309746 17963440) (.lf 17978418 21053481)) (.spT (.lf 15294824 17931407) (.lf 17960895 21018435))) (.lf 28455650 33325653)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p2 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15287338 17903824) (.lf 17952103 20989342)) (.spT (.lf 15287338 17868830) (.lf 17952103 20954347))) (.lf 28414001 33135564)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p3 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15279874 17840869) (.lf 17943338 20924881)) (.spT (.lf 15264981 17800154) (.lf 17925849 20881159))) (.lf 28400127 33053424)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p4 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15264959 17776872) (.lf 17925823 20857873)) (.spT (.lf 15257520 17743431) (.lf 17917088 20822930))) (.lf 28372406 32957107)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p5 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15250059 17715483) (.lf 17908326 20793476)) (.spT (.lf 15235195 17683574) (.lf 17890872 20758567))) (.lf 28344712 32872173)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p6 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15235174 17665847) (.lf 17890846 20740836)) (.spT (.lf 15220325 17633969) (.lf 17873409 20705961))) (.lf 28226864 32787311)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p7 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15282680 17664187) (.lf 17864686 20664896)) (.spT (.lf 15212896 17576974) (.lf 17864686 20647467))) (.lf 28213088 32705492)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p8 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15275313 17613449) (.lf 17856073 20612711)) (.spT (.lf 15205562 17578641) (.lf 17856073 20577904))) (.lf 28262008 32528362)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p9 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15198138 17556470) (.lf 17847354 20554268)) (.spT (.lf 15198138 17521680) (.lf 17847354 20519478))) (.lf 28248208 32536668)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p10 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15184551 17494914) (.lf 17831400 20490032)) (.spT (.lf 15246753 17539864) (.lf 17822689 20463899))) (.lf 28175691 32407129)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p11 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15239308 17442040) (.lf 17813986 20434233)) (.spT (.lf 15239308 17476799) (.lf 17813986 20399406))) (.lf 28161933 32291889)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p12 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15293893 17458858) (.lf 17796530 20378601)) (.spT (.lf 15224375 17363246) (.lf 17796530 20352507))) (.lf 28134337 32207242)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p13 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15216945 17395891) (.lf 17787845 20314209)) (.spT (.lf 15216945 17378503) (.lf 17787845 20296821))) (.lf 28120607 32137077)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p14 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15209530 17352130) (.lf 17779176 20269026)) (.spT (.lf 15132683 17318813) (.lf 17770491 20234284))) (.lf 28137978 32052924)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_90_p15 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15200850 17298111) (.lf 17769030 20213343)) (.spT (.lf 15131439 17272133) (.lf 17769030 20187364))) (.lf 28124238 31938044)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_90 :
    evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15324704 18033786) (.lf 17995983 21126845)) (.spT (.lf 15317236 17991443) (.lf 17987213 21082996))) (.lf 28483453 33411008)) (.spT (.spC (.spT (.lf 15309746 17963440) (.lf 17978418 21053481)) (.spT (.lf 15294824 17931407) (.lf 17960895 21018435))) (.lf 28455650 33325653))) (.spC (.spT (.spC (.spT (.lf 15287338 17903824) (.lf 17952103 20989342)) (.spT (.lf 15287338 17868830) (.lf 17952103 20954347))) (.lf 28414001 33135564)) (.spT (.spC (.spT (.lf 15279874 17840869) (.lf 17943338 20924881)) (.spT (.lf 15264981 17800154) (.lf 17925849 20881159))) (.lf 28400127 33053424)))) (.spC (.spC (.spT (.spC (.spT (.lf 15264959 17776872) (.lf 17925823 20857873)) (.spT (.lf 15257520 17743431) (.lf 17917088 20822930))) (.lf 28372406 32957107)) (.spT (.spC (.spT (.lf 15250059 17715483) (.lf 17908326 20793476)) (.spT (.lf 15235195 17683574) (.lf 17890872 20758567))) (.lf 28344712 32872173))) (.spC (.spT (.spC (.spT (.lf 15235174 17665847) (.lf 17890846 20740836)) (.spT (.lf 15220325 17633969) (.lf 17873409 20705961))) (.lf 28226864 32787311)) (.spT (.spC (.spT (.lf 15282680 17664187) (.lf 17864686 20664896)) (.spT (.lf 15212896 17576974) (.lf 17864686 20647467))) (.lf 28213088 32705492))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15275313 17613449) (.lf 17856073 20612711)) (.spT (.lf 15205562 17578641) (.lf 17856073 20577904))) (.lf 28262008 32528362)) (.spT (.spC (.spT (.lf 15198138 17556470) (.lf 17847354 20554268)) (.spT (.lf 15198138 17521680) (.lf 17847354 20519478))) (.lf 28248208 32536668))) (.spC (.spT (.spC (.spT (.lf 15184551 17494914) (.lf 17831400 20490032)) (.spT (.lf 15246753 17539864) (.lf 17822689 20463899))) (.lf 28175691 32407129)) (.spT (.spC (.spT (.lf 15239308 17442040) (.lf 17813986 20434233)) (.spT (.lf 15239308 17476799) (.lf 17813986 20399406))) (.lf 28161933 32291889)))) (.spC (.spC (.spT (.spC (.spT (.lf 15293893 17458858) (.lf 17796530 20378601)) (.spT (.lf 15224375 17363246) (.lf 17796530 20352507))) (.lf 28134337 32207242)) (.spT (.spC (.spT (.lf 15216945 17395891) (.lf 17787845 20314209)) (.spT (.lf 15216945 17378503) (.lf 17787845 20296821))) (.lf 28120607 32137077))) (.spC (.spT (.spC (.spT (.lf 15209530 17352130) (.lf 17779176 20269026)) (.spT (.lf 15132683 17318813) (.lf 17770491 20234284))) (.lf 28137978 32052924)) (.spT (.spC (.spT (.lf 15200850 17298111) (.lf 17769030 20213343)) (.spT (.lf 15131439 17272133) (.lf 17769030 20187364))) (.lf 28124238 31938044)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) c4_B13_sub_90_p0 c4_B13_sub_90_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) c4_B13_sub_90_p2 c4_B13_sub_90_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) c4_B13_sub_90_p4 c4_B13_sub_90_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) c4_B13_sub_90_p6 c4_B13_sub_90_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) c4_B13_sub_90_p8 c4_B13_sub_90_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) c4_B13_sub_90_p10 c4_B13_sub_90_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) c4_B13_sub_90_p12 c4_B13_sub_90_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) c4_B13_sub_90_p14 c4_B13_sub_90_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15721273 19093164) (.lf 18377379 22323563)) (.spT (.lf 15705950 19051534) (.lf 18359467 22278784))) (.lf 29087113 35283383)) (.spT (.spC (.spT (.lf 15634174 19020096) (.lf 18359397 22247333)) (.spT (.lf 15682951 18980117) (.lf 18332582 22202641))) (.lf 29030357 35155051))) (.spC (.spT (.spC (.spT (.lf 15603728 18868781) (.lf 18323644 22161310)) (.spT (.lf 15588519 18827342) (.lf 18305784 22116662))) (.lf 29002063 35056448)) (.spT (.spC (.spT (.lf 15580893 18785500) (.lf 18296828 22073212)) (.spT (.lf 15565707 18753038) (.lf 18278995 22037545))) (.lf 28959621 34931645)))) (.spC (.spC (.spT (.spC (.spT (.lf 15558192 18850755) (.lf 18270170 21990940)) (.spT (.lf 15543028 18675604) (.lf 18252363 21955326))) (.lf 28917426 34738545)) (.spT (.spC (.spT (.lf 15535423 18767482) (.lf 18243433 21903072)) (.spT (.lf 15520282 18610369) (.lf 18225652 21885291))) (.lf 28875108 34614241))) (.spC (.spT (.spC (.spT (.lf 15512674 18582635) (.lf 18216718 21855951)) (.spT (.lf 15497554 18674739) (.lf 18198963 21802686))) (.lf 28832824 34604820)) (.spT (.spC (.spT (.lf 15489961 18635540) (.lf 18190046 21761954)) (.spT (.lf 15474864 18603129) (.lf 18172317 21726496))) (.lf 28790609 34492157))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15467089 18569718) (.lf 18163187 21691516)) (.spT (.lf 15522895 18537355) (.lf 18145484 21656110))) (.lf 28748098 34379139)) (.spT (.spC (.spT (.lf 15451999 18487424) (.lf 18145467 21606176)) (.spT (.lf 15436939 18455093) (.lf 18127781 21570805))) (.lf 28720051 34098491))) (.spC (.spT (.spC (.spT (.lf 15429379 18427456) (.lf 18118904 21541643)) (.spT (.lf 15414341 18395172) (.lf 18101244 21506323))) (.lf 28678008 33998010)) (.spT (.spC (.spT (.lf 15414319 18359919) (.lf 18101218 21471065)) (.spT (.lf 15399295 18327666) (.lf 18083576 21435780))) (.lf 28558773 33900661)))) (.spC (.spC (.spT (.spC (.spT (.lf 15391805 18291905) (.lf 18074780 21398508)) (.spT (.lf 15376803 18259699) (.lf 18057164 21363274))) (.lf 28608170 33789307)) (.spT (.spC (.spT (.lf 15376759 18224331) (.lf 18057112 21327897)) (.spT (.lf 15369270 18190661) (.lf 18048317 21292715))) (.lf 28566284 33700555))) (.spC (.spT (.spC (.spT (.lf 15361772 18156980) (.lf 18039512 21257522)) (.spT (.lf 15346800 18124838) (.lf 18021930 21222357))) (.lf 28552349 33606562)) (.spT (.spC (.spT (.lf 15339281 18088439) (.lf 18013100 21184441)) (.spT (.lf 15331805 18054835) (.lf 18004322 21149327))) (.lf 28510545 33506622)))))) = true) ∧
    (evalC4Tree fn4_B13_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15324704 18033786) (.lf 17995983 21126845)) (.spT (.lf 15317236 17991443) (.lf 17987213 21082996))) (.lf 28483453 33411008)) (.spT (.spC (.spT (.lf 15309746 17963440) (.lf 17978418 21053481)) (.spT (.lf 15294824 17931407) (.lf 17960895 21018435))) (.lf 28455650 33325653))) (.spC (.spT (.spC (.spT (.lf 15287338 17903824) (.lf 17952103 20989342)) (.spT (.lf 15287338 17868830) (.lf 17952103 20954347))) (.lf 28414001 33135564)) (.spT (.spC (.spT (.lf 15279874 17840869) (.lf 17943338 20924881)) (.spT (.lf 15264981 17800154) (.lf 17925849 20881159))) (.lf 28400127 33053424)))) (.spC (.spC (.spT (.spC (.spT (.lf 15264959 17776872) (.lf 17925823 20857873)) (.spT (.lf 15257520 17743431) (.lf 17917088 20822930))) (.lf 28372406 32957107)) (.spT (.spC (.spT (.lf 15250059 17715483) (.lf 17908326 20793476)) (.spT (.lf 15235195 17683574) (.lf 17890872 20758567))) (.lf 28344712 32872173))) (.spC (.spT (.spC (.spT (.lf 15235174 17665847) (.lf 17890846 20740836)) (.spT (.lf 15220325 17633969) (.lf 17873409 20705961))) (.lf 28226864 32787311)) (.spT (.spC (.spT (.lf 15282680 17664187) (.lf 17864686 20664896)) (.spT (.lf 15212896 17576974) (.lf 17864686 20647467))) (.lf 28213088 32705492))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15275313 17613449) (.lf 17856073 20612711)) (.spT (.lf 15205562 17578641) (.lf 17856073 20577904))) (.lf 28262008 32528362)) (.spT (.spC (.spT (.lf 15198138 17556470) (.lf 17847354 20554268)) (.spT (.lf 15198138 17521680) (.lf 17847354 20519478))) (.lf 28248208 32536668))) (.spC (.spT (.spC (.spT (.lf 15184551 17494914) (.lf 17831400 20490032)) (.spT (.lf 15246753 17539864) (.lf 17822689 20463899))) (.lf 28175691 32407129)) (.spT (.spC (.spT (.lf 15239308 17442040) (.lf 17813986 20434233)) (.spT (.lf 15239308 17476799) (.lf 17813986 20399406))) (.lf 28161933 32291889)))) (.spC (.spC (.spT (.spC (.spT (.lf 15293893 17458858) (.lf 17796530 20378601)) (.spT (.lf 15224375 17363246) (.lf 17796530 20352507))) (.lf 28134337 32207242)) (.spT (.spC (.spT (.lf 15216945 17395891) (.lf 17787845 20314209)) (.spT (.lf 15216945 17378503) (.lf 17787845 20296821))) (.lf 28120607 32137077))) (.spC (.spT (.spC (.spT (.lf 15209530 17352130) (.lf 17779176 20269026)) (.spT (.lf 15132683 17318813) (.lf 17770491 20234284))) (.lf 28137978 32052924)) (.spT (.spC (.spT (.lf 15200850 17298111) (.lf 17769030 20213343)) (.spT (.lf 15131439 17272133) (.lf 17769030 20187364))) (.lf 28124238 31938044)))))) = true) :=
  ⟨c4_B13_sub_89, c4_B13_sub_90⟩
