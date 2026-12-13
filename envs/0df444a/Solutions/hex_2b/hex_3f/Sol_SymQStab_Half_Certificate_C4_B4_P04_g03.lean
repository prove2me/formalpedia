-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P04_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:26:20.215719+00:00
-- url     : https://prove2.me/submissions/f83b8b59-fc0b-4a76-8e17-6d9933e6c474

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_102_p0 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18829324 18829324) (.lf 20470244 22273218)) (.spT (.lf 18804130 18804130) (.lf 20460269 22243291))) (.lf 32399632 35254393)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p1 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18779147 18779147) (.lf 20430302 22212650)) (.spT (.lf 18754371 18754371) (.lf 20410390 22172824))) (.lf 32233431 35138626)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p2 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18729801 18729801) (.lf 20390429 22145086)) (.spT (.lf 18705437 18705437) (.lf 20370555 22105339))) (.lf 32170521 35035898)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p3 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18681275 18681275) (.lf 20350623 22080562)) (.spT (.lf 18657315 18657315) (.lf 20330788 22040892))) (.lf 32210299 34946209)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p4 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18633556 18633556) (.lf 20301271 22006873)) (.spT (.lf 18609995 18609995) (.lf 20281485 21977193))) (.lf 32132188 34841320)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p5 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18586631 18586631) (.lf 20261659 21942663)) (.spT (.lf 18563464 18563464) (.lf 20241911 21903166))) (.lf 32069491 34752067)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p6 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18540490 18540490) (.lf 20222124 21876163)) (.spT (.lf 18517710 18517710) (.lf 20202415 21836744))) (.lf 32006916 34637480)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p7 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18495122 18495122) (.lf 20182666 21812158)) (.spT (.lf 18472723 18472723) (.lf 20162995 21772816))) (.lf 31944463 34548574)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p8 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18450514 18450514) (.lf 20143550 21748930)) (.spT (.lf 18428493 18428493) (.lf 20123917 21709664))) (.lf 31882552 34359125)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p9 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18406657 18406657) (.lf 20104246 21685174)) (.spT (.lf 18385007 18385007) (.lf 20084651 21665579))) (.lf 31820342 34270763)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p10 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18363541 18363541) (.lf 20065095 21621616)) (.spT (.lf 18342257 18342257) (.lf 20045538 21602060))) (.lf 31758374 34182696)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p11 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18321154 18321154) (.lf 20025943 21558108)) (.spT (.lf 18300231 18300231) (.lf 20006425 21538589))) (.lf 31696407 34094679)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p12 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18279487 18279487) (.lf 20006234 21513894)) (.spT (.lf 18258921 18258921) (.lf 19967273 21474934))) (.lf 31634379 34006452)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p13 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩ ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18238531 18238531) (.lf 19957504 21444694)) (.spT (.lf 18218316 18218316) (.lf 19947779 21425242))) (.lf 31588084 33909244)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p14 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩ ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18198275 18198275) (.lf 19928256 21390916)) (.spT (.lf 18178407 18178407) (.lf 19908832 21361781))) (.lf 31541790 33837198)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_102_p15 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18158712 18158712) (.lf 19889371 21337476)) (.spT (.lf 18139186 18139186) (.lf 19869986 21308398))) (.lf 31480245 33749780)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_102 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18829324 18829324) (.lf 20470244 22273218)) (.spT (.lf 18804130 18804130) (.lf 20460269 22243291))) (.lf 32399632 35254393)) (.spT (.spC (.spT (.lf 18779147 18779147) (.lf 20430302 22212650)) (.spT (.lf 18754371 18754371) (.lf 20410390 22172824))) (.lf 32233431 35138626))) (.spC (.spT (.spC (.spT (.lf 18729801 18729801) (.lf 20390429 22145086)) (.spT (.lf 18705437 18705437) (.lf 20370555 22105339))) (.lf 32170521 35035898)) (.spT (.spC (.spT (.lf 18681275 18681275) (.lf 20350623 22080562)) (.spT (.lf 18657315 18657315) (.lf 20330788 22040892))) (.lf 32210299 34946209)))) (.spC (.spC (.spT (.spC (.spT (.lf 18633556 18633556) (.lf 20301271 22006873)) (.spT (.lf 18609995 18609995) (.lf 20281485 21977193))) (.lf 32132188 34841320)) (.spT (.spC (.spT (.lf 18586631 18586631) (.lf 20261659 21942663)) (.spT (.lf 18563464 18563464) (.lf 20241911 21903166))) (.lf 32069491 34752067))) (.spC (.spT (.spC (.spT (.lf 18540490 18540490) (.lf 20222124 21876163)) (.spT (.lf 18517710 18517710) (.lf 20202415 21836744))) (.lf 32006916 34637480)) (.spT (.spC (.spT (.lf 18495122 18495122) (.lf 20182666 21812158)) (.spT (.lf 18472723 18472723) (.lf 20162995 21772816))) (.lf 31944463 34548574))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18450514 18450514) (.lf 20143550 21748930)) (.spT (.lf 18428493 18428493) (.lf 20123917 21709664))) (.lf 31882552 34359125)) (.spT (.spC (.spT (.lf 18406657 18406657) (.lf 20104246 21685174)) (.spT (.lf 18385007 18385007) (.lf 20084651 21665579))) (.lf 31820342 34270763))) (.spC (.spT (.spC (.spT (.lf 18363541 18363541) (.lf 20065095 21621616)) (.spT (.lf 18342257 18342257) (.lf 20045538 21602060))) (.lf 31758374 34182696)) (.spT (.spC (.spT (.lf 18321154 18321154) (.lf 20025943 21558108)) (.spT (.lf 18300231 18300231) (.lf 20006425 21538589))) (.lf 31696407 34094679)))) (.spC (.spC (.spT (.spC (.spT (.lf 18279487 18279487) (.lf 20006234 21513894)) (.spT (.lf 18258921 18258921) (.lf 19967273 21474934))) (.lf 31634379 34006452)) (.spT (.spC (.spT (.lf 18238531 18238531) (.lf 19957504 21444694)) (.spT (.lf 18218316 18218316) (.lf 19947779 21425242))) (.lf 31588084 33909244))) (.spC (.spT (.spC (.spT (.lf 18198275 18198275) (.lf 19928256 21390916)) (.spT (.lf 18178407 18178407) (.lf 19908832 21361781))) (.lf 31541790 33837198)) (.spT (.spC (.spT (.lf 18158712 18158712) (.lf 19889371 21337476)) (.spT (.lf 18139186 18139186) (.lf 19869986 21308398))) (.lf 31480245 33749780)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) c4_B4_sub_102_p0 c4_B4_sub_102_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) c4_B4_sub_102_p2 c4_B4_sub_102_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) c4_B4_sub_102_p4 c4_B4_sub_102_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) c4_B4_sub_102_p6 c4_B4_sub_102_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) c4_B4_sub_102_p8 c4_B4_sub_102_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) c4_B4_sub_102_p10 c4_B4_sub_102_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234591611956812465443090464768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234436869451901792908728074240, 0, true⟩) (by decide +kernel) c4_B4_sub_102_p12 c4_B4_sub_102_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234746354461723137977452855296, 0, true⟩) (by decide +kernel) c4_B4_sub_102_p14 c4_B4_sub_102_p15))))

private theorem c4_B4_sub_103_p0 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18119831 18119831) (.lf 19851125 21275936)) (.spT (.lf 18100643 18100643) (.lf 19841451 21256588))) (.lf 31419711 33664372)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p1 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩ ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18081624 18081624) (.lf 19822075 21229332)) (.spT (.lf 18062770 18062770) (.lf 19802755 21200353))) (.lf 31373731 33580319)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p2 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩ ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18044082 18044082) (.lf 19793024 21173075)) (.spT (.lf 18025559 18025559) (.lf 19773733 21144138))) (.lf 31327751 33496315)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p3 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 18007198 18007198) (.lf 19764059 21129393)) (.spT (.lf 17989000 17989000) (.lf 19744796 21090867))) (.lf 31281905 33424967)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p4 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17970963 17970963) (.lf 19735056 21076052)) (.spT (.lf 17953086 17953086) (.lf 19715821 21037582))) (.lf 31236000 33353583)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p5 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩ ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17935369 17935369) (.lf 19696548 21013438)) (.spT (.lf 17917810 17917810) (.lf 19677351 20994241))) (.lf 31175051 33267013)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p6 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩ ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17900408 17900408) (.lf 19667752 20960422)) (.spT (.lf 17883163 17883163) (.lf 19648583 20941253))) (.lf 31129474 33196082)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p7 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17866073 17866073) (.lf 19638956 20907406)) (.spT (.lf 17849138 17849138) (.lf 19619815 20888265))) (.lf 31083896 33125151)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p8 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17832357 17832357) (.lf 19610298 20873395)) (.spT (.lf 17815728 17815728) (.lf 19591185 20835168))) (.lf 31038537 33054199)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p9 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩ ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17799252 17799252) (.lf 19581586 20823783)) (.spT (.lf 17782927 17782927) (.lf 19572043 20795155))) (.lf 30993093 32884771)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p10 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩ ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17766751 17766751) (.lf 19562501 20780390)) (.spT (.lf 17750726 17750726) (.lf 19543434 20742257))) (.lf 30962885 32928231)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p11 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17734848 17734848) (.lf 19533873 20712068)) (.spT (.lf 17719119 17719119) (.lf 19514834 20693029))) (.lf 30917574 32746936)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p12 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17703536 17703536) (.lf 19505207 20697366)) (.spT (.lf 17688100 17688100) (.lf 19486196 20659344))) (.lf 30872203 32676552)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p13 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩ ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17672808 17672808) (.lf 19486159 20641758)) (.spT (.lf 17657662 17657662) (.lf 19467167 20603774))) (.lf 30842055 32707469)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p14 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩ ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17642659 17642659) (.lf 19457671 20582538)) (.spT (.lf 17627799 17627799) (.lf 19438706 20563574))) (.lf 30796964 32649574)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_103_p15 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17613081 17613081) (.lf 19438678 20539366)) (.spT (.lf 17598505 17598505) (.lf 19419732 20520419))) (.lf 30766903 32594622)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_103 :
    evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18119831 18119831) (.lf 19851125 21275936)) (.spT (.lf 18100643 18100643) (.lf 19841451 21256588))) (.lf 31419711 33664372)) (.spT (.spC (.spT (.lf 18081624 18081624) (.lf 19822075 21229332)) (.spT (.lf 18062770 18062770) (.lf 19802755 21200353))) (.lf 31373731 33580319))) (.spC (.spT (.spC (.spT (.lf 18044082 18044082) (.lf 19793024 21173075)) (.spT (.lf 18025559 18025559) (.lf 19773733 21144138))) (.lf 31327751 33496315)) (.spT (.spC (.spT (.lf 18007198 18007198) (.lf 19764059 21129393)) (.spT (.lf 17989000 17989000) (.lf 19744796 21090867))) (.lf 31281905 33424967)))) (.spC (.spC (.spT (.spC (.spT (.lf 17970963 17970963) (.lf 19735056 21076052)) (.spT (.lf 17953086 17953086) (.lf 19715821 21037582))) (.lf 31236000 33353583)) (.spT (.spC (.spT (.lf 17935369 17935369) (.lf 19696548 21013438)) (.spT (.lf 17917810 17917810) (.lf 19677351 20994241))) (.lf 31175051 33267013))) (.spC (.spT (.spC (.spT (.lf 17900408 17900408) (.lf 19667752 20960422)) (.spT (.lf 17883163 17883163) (.lf 19648583 20941253))) (.lf 31129474 33196082)) (.spT (.spC (.spT (.lf 17866073 17866073) (.lf 19638956 20907406)) (.spT (.lf 17849138 17849138) (.lf 19619815 20888265))) (.lf 31083896 33125151))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17832357 17832357) (.lf 19610298 20873395)) (.spT (.lf 17815728 17815728) (.lf 19591185 20835168))) (.lf 31038537 33054199)) (.spT (.spC (.spT (.lf 17799252 17799252) (.lf 19581586 20823783)) (.spT (.lf 17782927 17782927) (.lf 19572043 20795155))) (.lf 30993093 32884771))) (.spC (.spT (.spC (.spT (.lf 17766751 17766751) (.lf 19562501 20780390)) (.spT (.lf 17750726 17750726) (.lf 19543434 20742257))) (.lf 30962885 32928231)) (.spT (.spC (.spT (.lf 17734848 17734848) (.lf 19533873 20712068)) (.spT (.lf 17719119 17719119) (.lf 19514834 20693029))) (.lf 30917574 32746936)))) (.spC (.spC (.spT (.spC (.spT (.lf 17703536 17703536) (.lf 19505207 20697366)) (.spT (.lf 17688100 17688100) (.lf 19486196 20659344))) (.lf 30872203 32676552)) (.spT (.spC (.spT (.lf 17672808 17672808) (.lf 19486159 20641758)) (.spT (.lf 17657662 17657662) (.lf 19467167 20603774))) (.lf 30842055 32707469))) (.spC (.spT (.spC (.spT (.lf 17642659 17642659) (.lf 19457671 20582538)) (.spT (.lf 17627799 17627799) (.lf 19438706 20563574))) (.lf 30796964 32649574)) (.spT (.spC (.spT (.lf 17613081 17613081) (.lf 19438678 20539366)) (.spT (.lf 17598505 17598505) (.lf 19419732 20520419))) (.lf 30766903 32594622)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235210581976455155580540026880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235055839471544483046177636352, 0, true⟩) (by decide +kernel) c4_B4_sub_103_p0 c4_B4_sub_103_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235365324481365828114902417408, 0, true⟩) (by decide +kernel) c4_B4_sub_103_p2 c4_B4_sub_103_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235829551996097845717989588992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235674809491187173183627198464, 0, true⟩) (by decide +kernel) c4_B4_sub_103_p4 c4_B4_sub_103_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235984294501008518252351979520, 0, true⟩) (by decide +kernel) c4_B4_sub_103_p6 c4_B4_sub_103_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236448522015740535855439151104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236293779510829863321076760576, 0, true⟩) (by decide +kernel) c4_B4_sub_103_p8 c4_B4_sub_103_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236603264520651208389801541632, 0, true⟩) (by decide +kernel) c4_B4_sub_103_p10 c4_B4_sub_103_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237067492035383225992888713216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236912749530472553458526322688, 0, true⟩) (by decide +kernel) c4_B4_sub_103_p12 c4_B4_sub_103_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237222234540293898527251103744, 0, true⟩) (by decide +kernel) c4_B4_sub_103_p14 c4_B4_sub_103_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18829324 18829324) (.lf 20470244 22273218)) (.spT (.lf 18804130 18804130) (.lf 20460269 22243291))) (.lf 32399632 35254393)) (.spT (.spC (.spT (.lf 18779147 18779147) (.lf 20430302 22212650)) (.spT (.lf 18754371 18754371) (.lf 20410390 22172824))) (.lf 32233431 35138626))) (.spC (.spT (.spC (.spT (.lf 18729801 18729801) (.lf 20390429 22145086)) (.spT (.lf 18705437 18705437) (.lf 20370555 22105339))) (.lf 32170521 35035898)) (.spT (.spC (.spT (.lf 18681275 18681275) (.lf 20350623 22080562)) (.spT (.lf 18657315 18657315) (.lf 20330788 22040892))) (.lf 32210299 34946209)))) (.spC (.spC (.spT (.spC (.spT (.lf 18633556 18633556) (.lf 20301271 22006873)) (.spT (.lf 18609995 18609995) (.lf 20281485 21977193))) (.lf 32132188 34841320)) (.spT (.spC (.spT (.lf 18586631 18586631) (.lf 20261659 21942663)) (.spT (.lf 18563464 18563464) (.lf 20241911 21903166))) (.lf 32069491 34752067))) (.spC (.spT (.spC (.spT (.lf 18540490 18540490) (.lf 20222124 21876163)) (.spT (.lf 18517710 18517710) (.lf 20202415 21836744))) (.lf 32006916 34637480)) (.spT (.spC (.spT (.lf 18495122 18495122) (.lf 20182666 21812158)) (.spT (.lf 18472723 18472723) (.lf 20162995 21772816))) (.lf 31944463 34548574))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18450514 18450514) (.lf 20143550 21748930)) (.spT (.lf 18428493 18428493) (.lf 20123917 21709664))) (.lf 31882552 34359125)) (.spT (.spC (.spT (.lf 18406657 18406657) (.lf 20104246 21685174)) (.spT (.lf 18385007 18385007) (.lf 20084651 21665579))) (.lf 31820342 34270763))) (.spC (.spT (.spC (.spT (.lf 18363541 18363541) (.lf 20065095 21621616)) (.spT (.lf 18342257 18342257) (.lf 20045538 21602060))) (.lf 31758374 34182696)) (.spT (.spC (.spT (.lf 18321154 18321154) (.lf 20025943 21558108)) (.spT (.lf 18300231 18300231) (.lf 20006425 21538589))) (.lf 31696407 34094679)))) (.spC (.spC (.spT (.spC (.spT (.lf 18279487 18279487) (.lf 20006234 21513894)) (.spT (.lf 18258921 18258921) (.lf 19967273 21474934))) (.lf 31634379 34006452)) (.spT (.spC (.spT (.lf 18238531 18238531) (.lf 19957504 21444694)) (.spT (.lf 18218316 18218316) (.lf 19947779 21425242))) (.lf 31588084 33909244))) (.spC (.spT (.spC (.spT (.lf 18198275 18198275) (.lf 19928256 21390916)) (.spT (.lf 18178407 18178407) (.lf 19908832 21361781))) (.lf 31541790 33837198)) (.spT (.spC (.spT (.lf 18158712 18158712) (.lf 19889371 21337476)) (.spT (.lf 18139186 18139186) (.lf 19869986 21308398))) (.lf 31480245 33749780)))))) = true) ∧
    (evalC4Tree fn4_B4_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 18119831 18119831) (.lf 19851125 21275936)) (.spT (.lf 18100643 18100643) (.lf 19841451 21256588))) (.lf 31419711 33664372)) (.spT (.spC (.spT (.lf 18081624 18081624) (.lf 19822075 21229332)) (.spT (.lf 18062770 18062770) (.lf 19802755 21200353))) (.lf 31373731 33580319))) (.spC (.spT (.spC (.spT (.lf 18044082 18044082) (.lf 19793024 21173075)) (.spT (.lf 18025559 18025559) (.lf 19773733 21144138))) (.lf 31327751 33496315)) (.spT (.spC (.spT (.lf 18007198 18007198) (.lf 19764059 21129393)) (.spT (.lf 17989000 17989000) (.lf 19744796 21090867))) (.lf 31281905 33424967)))) (.spC (.spC (.spT (.spC (.spT (.lf 17970963 17970963) (.lf 19735056 21076052)) (.spT (.lf 17953086 17953086) (.lf 19715821 21037582))) (.lf 31236000 33353583)) (.spT (.spC (.spT (.lf 17935369 17935369) (.lf 19696548 21013438)) (.spT (.lf 17917810 17917810) (.lf 19677351 20994241))) (.lf 31175051 33267013))) (.spC (.spT (.spC (.spT (.lf 17900408 17900408) (.lf 19667752 20960422)) (.spT (.lf 17883163 17883163) (.lf 19648583 20941253))) (.lf 31129474 33196082)) (.spT (.spC (.spT (.lf 17866073 17866073) (.lf 19638956 20907406)) (.spT (.lf 17849138 17849138) (.lf 19619815 20888265))) (.lf 31083896 33125151))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17832357 17832357) (.lf 19610298 20873395)) (.spT (.lf 17815728 17815728) (.lf 19591185 20835168))) (.lf 31038537 33054199)) (.spT (.spC (.spT (.lf 17799252 17799252) (.lf 19581586 20823783)) (.spT (.lf 17782927 17782927) (.lf 19572043 20795155))) (.lf 30993093 32884771))) (.spC (.spT (.spC (.spT (.lf 17766751 17766751) (.lf 19562501 20780390)) (.spT (.lf 17750726 17750726) (.lf 19543434 20742257))) (.lf 30962885 32928231)) (.spT (.spC (.spT (.lf 17734848 17734848) (.lf 19533873 20712068)) (.spT (.lf 17719119 17719119) (.lf 19514834 20693029))) (.lf 30917574 32746936)))) (.spC (.spC (.spT (.spC (.spT (.lf 17703536 17703536) (.lf 19505207 20697366)) (.spT (.lf 17688100 17688100) (.lf 19486196 20659344))) (.lf 30872203 32676552)) (.spT (.spC (.spT (.lf 17672808 17672808) (.lf 19486159 20641758)) (.spT (.lf 17657662 17657662) (.lf 19467167 20603774))) (.lf 30842055 32707469))) (.spC (.spT (.spC (.spT (.lf 17642659 17642659) (.lf 19457671 20582538)) (.spT (.lf 17627799 17627799) (.lf 19438706 20563574))) (.lf 30796964 32649574)) (.spT (.spC (.spT (.lf 17613081 17613081) (.lf 19438678 20539366)) (.spT (.lf 17598505 17598505) (.lf 19419732 20520419))) (.lf 30766903 32594622)))))) = true) :=
  ⟨c4_B4_sub_102, c4_B4_sub_103⟩
