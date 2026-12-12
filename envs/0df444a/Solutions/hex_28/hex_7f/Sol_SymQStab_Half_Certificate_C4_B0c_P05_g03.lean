-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P05_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:43:52.232602+00:00
-- url     : https://prove2.me/submissions/77ed7201-c353-4366-bc0e-78afb015e184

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_91_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12281220 12281220) (.lf 13378183 13757887)) (.spT (.lf 12257178 12257178) (.lf 13352079 13731783))) (.spC (.lf 18462530 18979612) (.lf 18462530 18979612))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_91_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12233268 12233268) (.lf 13332521 13713700)) (.spT (.lf 12209488 12209488) (.lf 13313000 13687673))) (.spC (.lf 18408493 18933157) (.lf 18408493 18933157))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_91_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23905908 23905908) (.lf 29077786 29077786)) (.spT (.lf 23846916 23846916) (.lf 29013829 29013829))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_91_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12185839 12185839) (.lf 13289365 13670470)) (.spT (.lf 12162318 12162318) (.lf 13263434 13644539))) (.spC (.lf 18339956 18857528) (.lf 18339956 18857528))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_91_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12138925 12138925) (.lf 13237560 13618884)) (.spT (.lf 12115658 12115658) (.lf 13211706 13593030))) (.spC (.lf 18286304 18803696) (.lf 18286304 18803696))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_91_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23788652 23788652) (.lf 28950691 28950691)) (.spT (.lf 23731103 23731103) (.lf 28888359 28888359))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_91_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12092517 12092517) (.lf 13188155 13563985)) (.spT (.lf 12069501 12069501) (.lf 13162372 13544648))) (.spC (.lf 18235864 18753833) (.lf 18235864 18753833))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_91_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12046609 12046609) (.lf 13145975 13528564)) (.spT (.lf 12023839 12023839) (.lf 13120399 13496594))) (.spC (.lf 18173656 18691415) (.lf 18173656 18691415))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_91_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23674259 23674259) (.lf 28826821 28826821)) (.spT (.lf 23618107 23618107) (.lf 28766062 28766062))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_91_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12001191 12001191) (.lf 13092845 13468791)) (.spT (.lf 11978664 11978664) (.lf 13067348 13443294))) (.spC (.lf 18178835 18689535) (.lf 18125577 18654030))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_91_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11956256 11956256) (.lf 13054600 13425653)) (.spT (.lf 11933967 11933967) (.lf 13022821 13400230))) (.spC (.lf 18108031 18635007) (.spT (.lf 17071868 17071868) (.lf 18090330 18626156)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_91_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23562637 23562637) (.lf 28706071 28706071)) (.spT (.lf 23507839 23507839) (.lf 28646835 28646835))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_91 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12281220 12281220) (.lf 13378183 13757887)) (.spT (.lf 12257178 12257178) (.lf 13352079 13731783))) (.spC (.lf 18462530 18979612) (.lf 18462530 18979612))) (.spT (.spC (.spT (.lf 12233268 12233268) (.lf 13332521 13713700)) (.spT (.lf 12209488 12209488) (.lf 13313000 13687673))) (.spC (.lf 18408493 18933157) (.lf 18408493 18933157)))) (.spC (.spT (.lf 23905908 23905908) (.lf 29077786 29077786)) (.spT (.lf 23846916 23846916) (.lf 29013829 29013829)))) (.spT (.spC (.spT (.spC (.spT (.lf 12185839 12185839) (.lf 13289365 13670470)) (.spT (.lf 12162318 12162318) (.lf 13263434 13644539))) (.spC (.lf 18339956 18857528) (.lf 18339956 18857528))) (.spT (.spC (.spT (.lf 12138925 12138925) (.lf 13237560 13618884)) (.spT (.lf 12115658 12115658) (.lf 13211706 13593030))) (.spC (.lf 18286304 18803696) (.lf 18286304 18803696)))) (.spC (.spT (.lf 23788652 23788652) (.lf 28950691 28950691)) (.spT (.lf 23731103 23731103) (.lf 28888359 28888359))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12092517 12092517) (.lf 13188155 13563985)) (.spT (.lf 12069501 12069501) (.lf 13162372 13544648))) (.spC (.lf 18235864 18753833) (.lf 18235864 18753833))) (.spT (.spC (.spT (.lf 12046609 12046609) (.lf 13145975 13528564)) (.spT (.lf 12023839 12023839) (.lf 13120399 13496594))) (.spC (.lf 18173656 18691415) (.lf 18173656 18691415)))) (.spC (.spT (.lf 23674259 23674259) (.lf 28826821 28826821)) (.spT (.lf 23618107 23618107) (.lf 28766062 28766062)))) (.spT (.spC (.spT (.spC (.spT (.lf 12001191 12001191) (.lf 13092845 13468791)) (.spT (.lf 11978664 11978664) (.lf 13067348 13443294))) (.spC (.lf 18178835 18689535) (.lf 18125577 18654030))) (.spT (.spC (.spT (.lf 11956256 11956256) (.lf 13054600 13425653)) (.spT (.lf 11933967 11933967) (.lf 13022821 13400230))) (.spC (.lf 18108031 18635007) (.spT (.lf 17071868 17071868) (.lf 18090330 18626156))))) (.spC (.spT (.lf 23562637 23562637) (.lf 28706071 28706071)) (.spT (.lf 23507839 23507839) (.lf 28646835 28646835)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩) (by decide +kernel) c4_B0c_sub_91_p0 c4_B0c_sub_91_p1) c4_B0c_sub_91_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩) (by decide +kernel) c4_B0c_sub_91_p3 c4_B0c_sub_91_p4) c4_B0c_sub_91_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩) (by decide +kernel) c4_B0c_sub_91_p6 c4_B0c_sub_91_p7) c4_B0c_sub_91_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩) (by decide +kernel) c4_B0c_sub_91_p9 c4_B0c_sub_91_p10) c4_B0c_sub_91_p11)))

private theorem c4_B0c_sub_92_p0 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11911796 11911796) (.lf 13010128 13390048)) (.spT (.lf 11889743 11889743) (.lf 14456526 14456526))) (.spC (.lf 18063985 18575085) (.spT (.lf 17023310 17023310) (.lf 18037524 18566265)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_92_p1 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11867805 11867805) (.lf 14433520 14433520)) (.spT (.lf 11845982 11845982) (.lf 14410640 14410640))) (.spC (.spT (.lf 16999236 16999236) (.lf 18011141 18539652)) (.spT (.lf 16975298 16975298) (.lf 17993552 18522063)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_92_p2 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23453701 23453701) (.lf 28588344 28588344)) (.spT (.lf 23400213 23400213) (.lf 28530584 28530584))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_92_p3 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11824274 11824274) (.lf 14387884 14387884)) (.spT (.lf 11802679 11802679) (.lf 14365251 14365251))) (.spC (.spT (.lf 16951493 16951493) (.lf 17958511 18487576)) (.spT (.lf 16927823 16927823) (.lf 17932204 18461269)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_92_p4 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11781197 11781197) (.lf 14342740 14342740)) (.spT (.lf 11759826 11759826) (.lf 14320351 14320351))) (.spC (.lf 17897159 18408481) (.spT (.lf 16880877 16880877) (.lf 17888420 18417220)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_92_p5 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23347365 23347365) (.lf 28473545 28473545)) (.spT (.lf 23295148 23295148) (.lf 28417215 28417215))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_92_p6 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11738566 11738566) (.lf 14298083 14298083)) (.spT (.lf 11717416 11717416) (.lf 14275934 14275934))) (.spC (.spT (.lf 16857600 16857600) (.lf 17868054 18397432)) (.spT (.lf 16834452 16834452) (.lf 17841906 18371284)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_92_p7 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11696375 11696375) (.lf 14253903 14253903)) (.spT (.lf 11675442 11675442) (.lf 14231991 14231991))) (.spC (.spT (.lf 16811432 16811432) (.lf 17815808 18344960)) (.spT (.lf 16788540 16788540) (.lf 17789736 18318888)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_92_p8 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23243551 23243551) (.lf 28361583 28361583)) (.spT (.lf 23192564 23192564) (.lf 28306640 28306640))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_92_p9 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11654617 11654617) (.lf 14210195 14210195)) (.spT (.lf 11633898 11633898) (.lf 14188515 14188515))) (.spC (.spT (.lf 16765774 16765774) (.lf 17772397 18302136)) (.spT (.lf 16743133 16743133) (.lf 17746389 18276127)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_92_p10 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11613285 11613285) (.lf 14166951 14166951)) (.spT (.lf 11592777 11592777) (.lf 14145500 14145500))) (.spC (.spT (.lf 16720616 16720616) (.lf 17720406 18249919)) (.spT (.lf 16698223 16698223) (.lf 17703118 18232631)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_92_p11 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23142180 23142180) (.lf 28252373 28252373)) (.spT (.lf 23092387 23092387) (.lf 28198774 28198774))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_92 :
    evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11911796 11911796) (.lf 13010128 13390048)) (.spT (.lf 11889743 11889743) (.lf 14456526 14456526))) (.spC (.lf 18063985 18575085) (.spT (.lf 17023310 17023310) (.lf 18037524 18566265)))) (.spT (.spC (.spT (.lf 11867805 11867805) (.lf 14433520 14433520)) (.spT (.lf 11845982 11845982) (.lf 14410640 14410640))) (.spC (.spT (.lf 16999236 16999236) (.lf 18011141 18539652)) (.spT (.lf 16975298 16975298) (.lf 17993552 18522063))))) (.spC (.spT (.lf 23453701 23453701) (.lf 28588344 28588344)) (.spT (.lf 23400213 23400213) (.lf 28530584 28530584)))) (.spT (.spC (.spT (.spC (.spT (.lf 11824274 11824274) (.lf 14387884 14387884)) (.spT (.lf 11802679 11802679) (.lf 14365251 14365251))) (.spC (.spT (.lf 16951493 16951493) (.lf 17958511 18487576)) (.spT (.lf 16927823 16927823) (.lf 17932204 18461269)))) (.spT (.spC (.spT (.lf 11781197 11781197) (.lf 14342740 14342740)) (.spT (.lf 11759826 11759826) (.lf 14320351 14320351))) (.spC (.lf 17897159 18408481) (.spT (.lf 16880877 16880877) (.lf 17888420 18417220))))) (.spC (.spT (.lf 23347365 23347365) (.lf 28473545 28473545)) (.spT (.lf 23295148 23295148) (.lf 28417215 28417215))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11738566 11738566) (.lf 14298083 14298083)) (.spT (.lf 11717416 11717416) (.lf 14275934 14275934))) (.spC (.spT (.lf 16857600 16857600) (.lf 17868054 18397432)) (.spT (.lf 16834452 16834452) (.lf 17841906 18371284)))) (.spT (.spC (.spT (.lf 11696375 11696375) (.lf 14253903 14253903)) (.spT (.lf 11675442 11675442) (.lf 14231991 14231991))) (.spC (.spT (.lf 16811432 16811432) (.lf 17815808 18344960)) (.spT (.lf 16788540 16788540) (.lf 17789736 18318888))))) (.spC (.spT (.lf 23243551 23243551) (.lf 28361583 28361583)) (.spT (.lf 23192564 23192564) (.lf 28306640 28306640)))) (.spT (.spC (.spT (.spC (.spT (.lf 11654617 11654617) (.lf 14210195 14210195)) (.spT (.lf 11633898 11633898) (.lf 14188515 14188515))) (.spC (.spT (.lf 16765774 16765774) (.lf 17772397 18302136)) (.spT (.lf 16743133 16743133) (.lf 17746389 18276127)))) (.spT (.spC (.spT (.lf 11613285 11613285) (.lf 14166951 14166951)) (.spT (.lf 11592777 11592777) (.lf 14145500 14145500))) (.spC (.spT (.lf 16720616 16720616) (.lf 17720406 18249919)) (.spT (.lf 16698223 16698223) (.lf 17703118 18232631))))) (.spC (.spT (.lf 23142180 23142180) (.lf 28252373 28252373)) (.spT (.lf 23092387 23092387) (.lf 28198774 28198774)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩) (by decide +kernel) c4_B0c_sub_92_p0 c4_B0c_sub_92_p1) c4_B0c_sub_92_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩) (by decide +kernel) c4_B0c_sub_92_p3 c4_B0c_sub_92_p4) c4_B0c_sub_92_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩) (by decide +kernel) c4_B0c_sub_92_p6 c4_B0c_sub_92_p7) c4_B0c_sub_92_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩) (by decide +kernel) c4_B0c_sub_92_p9 c4_B0c_sub_92_p10) c4_B0c_sub_92_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12281220 12281220) (.lf 13378183 13757887)) (.spT (.lf 12257178 12257178) (.lf 13352079 13731783))) (.spC (.lf 18462530 18979612) (.lf 18462530 18979612))) (.spT (.spC (.spT (.lf 12233268 12233268) (.lf 13332521 13713700)) (.spT (.lf 12209488 12209488) (.lf 13313000 13687673))) (.spC (.lf 18408493 18933157) (.lf 18408493 18933157)))) (.spC (.spT (.lf 23905908 23905908) (.lf 29077786 29077786)) (.spT (.lf 23846916 23846916) (.lf 29013829 29013829)))) (.spT (.spC (.spT (.spC (.spT (.lf 12185839 12185839) (.lf 13289365 13670470)) (.spT (.lf 12162318 12162318) (.lf 13263434 13644539))) (.spC (.lf 18339956 18857528) (.lf 18339956 18857528))) (.spT (.spC (.spT (.lf 12138925 12138925) (.lf 13237560 13618884)) (.spT (.lf 12115658 12115658) (.lf 13211706 13593030))) (.spC (.lf 18286304 18803696) (.lf 18286304 18803696)))) (.spC (.spT (.lf 23788652 23788652) (.lf 28950691 28950691)) (.spT (.lf 23731103 23731103) (.lf 28888359 28888359))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12092517 12092517) (.lf 13188155 13563985)) (.spT (.lf 12069501 12069501) (.lf 13162372 13544648))) (.spC (.lf 18235864 18753833) (.lf 18235864 18753833))) (.spT (.spC (.spT (.lf 12046609 12046609) (.lf 13145975 13528564)) (.spT (.lf 12023839 12023839) (.lf 13120399 13496594))) (.spC (.lf 18173656 18691415) (.lf 18173656 18691415)))) (.spC (.spT (.lf 23674259 23674259) (.lf 28826821 28826821)) (.spT (.lf 23618107 23618107) (.lf 28766062 28766062)))) (.spT (.spC (.spT (.spC (.spT (.lf 12001191 12001191) (.lf 13092845 13468791)) (.spT (.lf 11978664 11978664) (.lf 13067348 13443294))) (.spC (.lf 18178835 18689535) (.lf 18125577 18654030))) (.spT (.spC (.spT (.lf 11956256 11956256) (.lf 13054600 13425653)) (.spT (.lf 11933967 11933967) (.lf 13022821 13400230))) (.spC (.lf 18108031 18635007) (.spT (.lf 17071868 17071868) (.lf 18090330 18626156))))) (.spC (.spT (.lf 23562637 23562637) (.lf 28706071 28706071)) (.spT (.lf 23507839 23507839) (.lf 28646835 28646835)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11911796 11911796) (.lf 13010128 13390048)) (.spT (.lf 11889743 11889743) (.lf 14456526 14456526))) (.spC (.lf 18063985 18575085) (.spT (.lf 17023310 17023310) (.lf 18037524 18566265)))) (.spT (.spC (.spT (.lf 11867805 11867805) (.lf 14433520 14433520)) (.spT (.lf 11845982 11845982) (.lf 14410640 14410640))) (.spC (.spT (.lf 16999236 16999236) (.lf 18011141 18539652)) (.spT (.lf 16975298 16975298) (.lf 17993552 18522063))))) (.spC (.spT (.lf 23453701 23453701) (.lf 28588344 28588344)) (.spT (.lf 23400213 23400213) (.lf 28530584 28530584)))) (.spT (.spC (.spT (.spC (.spT (.lf 11824274 11824274) (.lf 14387884 14387884)) (.spT (.lf 11802679 11802679) (.lf 14365251 14365251))) (.spC (.spT (.lf 16951493 16951493) (.lf 17958511 18487576)) (.spT (.lf 16927823 16927823) (.lf 17932204 18461269)))) (.spT (.spC (.spT (.lf 11781197 11781197) (.lf 14342740 14342740)) (.spT (.lf 11759826 11759826) (.lf 14320351 14320351))) (.spC (.lf 17897159 18408481) (.spT (.lf 16880877 16880877) (.lf 17888420 18417220))))) (.spC (.spT (.lf 23347365 23347365) (.lf 28473545 28473545)) (.spT (.lf 23295148 23295148) (.lf 28417215 28417215))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11738566 11738566) (.lf 14298083 14298083)) (.spT (.lf 11717416 11717416) (.lf 14275934 14275934))) (.spC (.spT (.lf 16857600 16857600) (.lf 17868054 18397432)) (.spT (.lf 16834452 16834452) (.lf 17841906 18371284)))) (.spT (.spC (.spT (.lf 11696375 11696375) (.lf 14253903 14253903)) (.spT (.lf 11675442 11675442) (.lf 14231991 14231991))) (.spC (.spT (.lf 16811432 16811432) (.lf 17815808 18344960)) (.spT (.lf 16788540 16788540) (.lf 17789736 18318888))))) (.spC (.spT (.lf 23243551 23243551) (.lf 28361583 28361583)) (.spT (.lf 23192564 23192564) (.lf 28306640 28306640)))) (.spT (.spC (.spT (.spC (.spT (.lf 11654617 11654617) (.lf 14210195 14210195)) (.spT (.lf 11633898 11633898) (.lf 14188515 14188515))) (.spC (.spT (.lf 16765774 16765774) (.lf 17772397 18302136)) (.spT (.lf 16743133 16743133) (.lf 17746389 18276127)))) (.spT (.spC (.spT (.lf 11613285 11613285) (.lf 14166951 14166951)) (.spT (.lf 11592777 11592777) (.lf 14145500 14145500))) (.spC (.spT (.lf 16720616 16720616) (.lf 17720406 18249919)) (.spT (.lf 16698223 16698223) (.lf 17703118 18232631))))) (.spC (.spT (.lf 23142180 23142180) (.lf 28252373 28252373)) (.spT (.lf 23092387 23092387) (.lf 28198774 28198774)))))) = true) :=
  ⟨c4_B0c_sub_91, c4_B0c_sub_92⟩
