-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:44:27.730044+00:00
-- url     : https://prove2.me/submissions/35ec49b9-7d7e-4794-b16b-a0a5dd674489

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

private theorem c4_B10_sub_17_p0 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 44278474 99905968) (.lf 44278474 99905968)) (.spC (.lf 44020039 97924635) (.lf 44020039 97924635))) (.spC (.spC (.lf 43849213 96387451) (.lf 43849213 96387451)) (.spC (.lf 43763654 95189618) (.lf 43763654 95189618)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_17_p1 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 43806100 94213192) (.lf 43806100 94213192)) (.spC (.lf 43848921 93442410) (.lf 43848921 93442410))) (.spC (.spC (.lf 43977553 92841488) (.lf 43977553 92841488)) (.spC (.lf 44106519 92325623) (.lf 44106519 92325623)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_17 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 44278474 99905968) (.lf 44278474 99905968)) (.spC (.lf 44020039 97924635) (.lf 44020039 97924635))) (.spC (.spC (.lf 43849213 96387451) (.lf 43849213 96387451)) (.spC (.lf 43763654 95189618) (.lf 43763654 95189618)))) (.spC (.spC (.spC (.lf 43806100 94213192) (.lf 43806100 94213192)) (.spC (.lf 43848921 93442410) (.lf 43848921 93442410))) (.spC (.spC (.lf 43977553 92841488) (.lf 43977553 92841488)) (.spC (.lf 44106519 92325623) (.lf 44106519 92325623))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B10_sub_17_p0 c4_B10_sub_17_p1)

private theorem c4_B10_sub_18_p0 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 79112001 179628516) (.lf 79112001 179628516)) (.lf 79344001 177772516)) (.spC (.lf 79965700 175906205) (.lf 79965700 175906205))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_18_p1 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 80905318 174485732) (.lf 80905318 174485732)) (.spC (.lf 82179417 173848682) (.lf 82179417 173848682))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_18 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 79112001 179628516) (.lf 79112001 179628516)) (.lf 79344001 177772516)) (.spC (.lf 79965700 175906205) (.lf 79965700 175906205))) (.spC (.spC (.lf 80905318 174485732) (.lf 80905318 174485732)) (.spC (.lf 82179417 173848682) (.lf 82179417 173848682)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B10_sub_18_p0 c4_B10_sub_18_p1)

theorem c4_B10_sub_19 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 148948985 340124828) (.lf 148948985 340124828)) (.spC (.lf 151737192 338070360) (.lf 151737192 338070360))) (.spC (.spC (.lf 154730613 337454136) (.lf 154730613 337454136)) (.spC (.lf 157782499 337759325) (.lf 157782499 337759325)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_20 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 241256360 559511358) (.lf 285933463 668970262)) (.lf 289323979 668405177)) (.spC (.lf 302632882 670141120) (.lf 302632882 670141120))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_21 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 471123913 1119125851) (.lf 558369082 1348144420)) (.spT (.lf 493737860 1125145768) (.lf 585170798 1353728111))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_22 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 919930604 2275216256) (.lf 1080285480 2730961693)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B10_sub_24_p0 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13358738 27667742) (.lf 16601150 34411959)) (.spT (.lf 13280616 27415934) (.lf 16504067 34120711))) (.spC (.spT (.lf 13190232 27172841) (.lf 16391744 33831987)) (.spT (.lf 12973227 26692738) (.lf 16280127 33560917)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_24_p1 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12898159 26591114) (.lf 16185925 33293099)) (.spT (.lf 12822805 26236629) (.lf 16091363 33025172))) (.spC (.spT (.lf 12747743 26025258) (.lf 15997168 32774063)) (.spT (.lf 12673268 25815460) (.lf 15903708 32524837)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_24_p2 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12488805 25497095) (.lf 15827397 32297929)) (.spT (.lf 12415843 25305658) (.lf 15734929 32066760))) (.spC (.spT (.lf 12355170 25123359) (.lf 15658038 31851422)) (.spT (.lf 12295019 24927419) (.lf 15581806 31622726)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_24_p3 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12174883 24627024) (.lf 15506319 31411039)) (.spT (.lf 12055275 24403334) (.lf 15430752 31214565))) (.spC (.spT (.lf 11996697 24166298) (.lf 15355772 31004416)) (.spT (.lf 11949926 23998391) (.lf 15295906 30809849)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_24_p4 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11883118 23735481) (.lf 15210391 30627689)) (.spT (.lf 11836790 23569627) (.lf 15151092 30434965))) (.spC (.spT (.lf 11779083 23425803) (.lf 15077226 30257671)) (.spT (.lf 11733161 23276096) (.lf 15018446 30081329)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_24_p5 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11453993 23127821) (.lf 14960317 29906715)) (.spT (.lf 11409338 22979275) (.lf 14901992 29731741))) (.spC (.spT (.lf 11364857 22628420) (.lf 14843895 29586496)) (.spT (.lf 11320549 22496402) (.lf 14786024 29427351)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_24_p6 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11288130 22474983) (.lf 14743680 29270898)) (.spT (.lf 11233227 22235649) (.lf 14671969 29113135))) (.spC (.spT (.lf 11200413 22098757) (.lf 14629110 28956153)) (.spT (.lf 11156746 21982908) (.lf 14572077 28813569)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_24_p7 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11004925 21757112) (.lf 14521963 28677735)) (.spT (.lf 10967329 21646096) (.lf 14472352 28543076))) (.spC (.spT (.lf 11048006 21637795) (.lf 14430048 28401881)) (.spT (.lf 10785617 21309590) (.lf 14380823 28275301)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_24 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13358738 27667742) (.lf 16601150 34411959)) (.spT (.lf 13280616 27415934) (.lf 16504067 34120711))) (.spC (.spT (.lf 13190232 27172841) (.lf 16391744 33831987)) (.spT (.lf 12973227 26692738) (.lf 16280127 33560917)))) (.spC (.spC (.spT (.lf 12898159 26591114) (.lf 16185925 33293099)) (.spT (.lf 12822805 26236629) (.lf 16091363 33025172))) (.spC (.spT (.lf 12747743 26025258) (.lf 15997168 32774063)) (.spT (.lf 12673268 25815460) (.lf 15903708 32524837))))) (.spC (.spC (.spC (.spT (.lf 12488805 25497095) (.lf 15827397 32297929)) (.spT (.lf 12415843 25305658) (.lf 15734929 32066760))) (.spC (.spT (.lf 12355170 25123359) (.lf 15658038 31851422)) (.spT (.lf 12295019 24927419) (.lf 15581806 31622726)))) (.spC (.spC (.spT (.lf 12174883 24627024) (.lf 15506319 31411039)) (.spT (.lf 12055275 24403334) (.lf 15430752 31214565))) (.spC (.spT (.lf 11996697 24166298) (.lf 15355772 31004416)) (.spT (.lf 11949926 23998391) (.lf 15295906 30809849)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11883118 23735481) (.lf 15210391 30627689)) (.spT (.lf 11836790 23569627) (.lf 15151092 30434965))) (.spC (.spT (.lf 11779083 23425803) (.lf 15077226 30257671)) (.spT (.lf 11733161 23276096) (.lf 15018446 30081329)))) (.spC (.spC (.spT (.lf 11453993 23127821) (.lf 14960317 29906715)) (.spT (.lf 11409338 22979275) (.lf 14901992 29731741))) (.spC (.spT (.lf 11364857 22628420) (.lf 14843895 29586496)) (.spT (.lf 11320549 22496402) (.lf 14786024 29427351))))) (.spC (.spC (.spC (.spT (.lf 11288130 22474983) (.lf 14743680 29270898)) (.spT (.lf 11233227 22235649) (.lf 14671969 29113135))) (.spC (.spT (.lf 11200413 22098757) (.lf 14629110 28956153)) (.spT (.lf 11156746 21982908) (.lf 14572077 28813569)))) (.spC (.spC (.spT (.lf 11004925 21757112) (.lf 14521963 28677735)) (.spT (.lf 10967329 21646096) (.lf 14472352 28543076))) (.spC (.spT (.lf 11048006 21637795) (.lf 14430048 28401881)) (.spT (.lf 10785617 21309590) (.lf 14380823 28275301))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B10_sub_24_p0 c4_B10_sub_24_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B10_sub_24_p2 c4_B10_sub_24_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B10_sub_24_p4 c4_B10_sub_24_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B10_sub_24_p6 c4_B10_sub_24_p7)))

private theorem c4_B10_sub_25_p0 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 10752085 21186529) (.lf 14336113 28130584)) (.spT (.spC (.lf 10720646 21095051) (.lf 10720646 21095051)) (.lf 14294194 28018801))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_25_p1 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 10689207 21003572) (.spT (.lf 8952961 17531244) (.lf 10710084 20961818))) (.lf 14252276 27907019)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_25_p2 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8939834 17474915) (.lf 10694380 20900459)) (.spT (.lf 8834736 17342659) (.lf 10668360 20843214))) (.lf 14210602 27768108)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_25_p3 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8817521 17289925) (.lf 10647573 20783660)) (.spT (.lf 8796036 17230983) (.lf 10621629 20716205))) (.lf 14169090 27657191)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_25_p4 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8774601 17180320) (.lf 10595745 20657048)) (.spT (.lf 8840081 17125026) (.lf 10575050 20594964))) (.lf 14127660 27532900)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_25_p5 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8740367 17077903) (.lf 10554406 20541068)) (.spT (.lf 8723280 17022771) (.lf 10533772 20479165))) (.lf 14086297 27422582)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_25_p6 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8702003 16969071) (.lf 10508079 20417034)) (.spT (.lf 8676434 16917450) (.lf 10477204 20355283))) (.lf 14051940 27312640)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_25_p7 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8659808 16876359) (.lf 10457127 20307604)) (.spT (.lf 8642811 16821521) (.lf 10436602 20246031))) (.lf 14011250 27203766)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_25_p8 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8624214 16688459) (.lf 10414146 20186961)) (.spT (.lf 8607436 16644613) (.lf 10393885 20136308))) (.lf 13977093 27094463)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_25_p9 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8582276 16677522) (.lf 10363503 20078046)) (.spT (.lf 8573911 16630332) (.lf 10353402 20027542))) (.lf 13936237 26985560)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_25_p10 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8557182 16580566) (.lf 10333200 19971147)) (.spT (.lf 8540485 16531735) (.lf 10313038 19915701))) (.lf 13909045 26890385)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_25_p11 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8523722 16329433) (.lf 10292796 19867582)) (.spT (.lf 8507074 16286086) (.lf 10272693 19817324))) (.lf 13868189 26781573)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_25_p12 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8490475 16236935) (.lf 10252649 19761283)) (.spT (.lf 8393917 16198688) (.lf 10232585 19716139))) (.lf 13841129 26686863)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_25_p13 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8377587 16154816) (.lf 10212678 19665424)) (.spT (.lf 8352971 16105115) (.lf 10182670 19605408))) (.lf 13800671 26585764)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_25_p14 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8346155 16065601) (.lf 10174360 19563037)) (.spT (.lf 8325897 16019761) (.lf 10149665 19508708))) (.lf 13773743 26498248)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_25 :
    evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10752085 21186529) (.lf 14336113 28130584)) (.spT (.spC (.lf 10720646 21095051) (.lf 10720646 21095051)) (.lf 14294194 28018801))) (.spC (.spT (.spC (.lf 10689207 21003572) (.spT (.lf 8952961 17531244) (.lf 10710084 20961818))) (.lf 14252276 27907019)) (.spT (.spC (.spT (.lf 8939834 17474915) (.lf 10694380 20900459)) (.spT (.lf 8834736 17342659) (.lf 10668360 20843214))) (.lf 14210602 27768108)))) (.spC (.spC (.spT (.spC (.spT (.lf 8817521 17289925) (.lf 10647573 20783660)) (.spT (.lf 8796036 17230983) (.lf 10621629 20716205))) (.lf 14169090 27657191)) (.spT (.spC (.spT (.lf 8774601 17180320) (.lf 10595745 20657048)) (.spT (.lf 8840081 17125026) (.lf 10575050 20594964))) (.lf 14127660 27532900))) (.spC (.spT (.spC (.spT (.lf 8740367 17077903) (.lf 10554406 20541068)) (.spT (.lf 8723280 17022771) (.lf 10533772 20479165))) (.lf 14086297 27422582)) (.spT (.spC (.spT (.lf 8702003 16969071) (.lf 10508079 20417034)) (.spT (.lf 8676434 16917450) (.lf 10477204 20355283))) (.lf 14051940 27312640))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8659808 16876359) (.lf 10457127 20307604)) (.spT (.lf 8642811 16821521) (.lf 10436602 20246031))) (.lf 14011250 27203766)) (.spT (.spC (.spT (.lf 8624214 16688459) (.lf 10414146 20186961)) (.spT (.lf 8607436 16644613) (.lf 10393885 20136308))) (.lf 13977093 27094463))) (.spC (.spT (.spC (.spT (.lf 8582276 16677522) (.lf 10363503 20078046)) (.spT (.lf 8573911 16630332) (.lf 10353402 20027542))) (.lf 13936237 26985560)) (.spT (.spC (.spT (.lf 8557182 16580566) (.lf 10333200 19971147)) (.spT (.lf 8540485 16531735) (.lf 10313038 19915701))) (.lf 13909045 26890385)))) (.spC (.spC (.spT (.spC (.spT (.lf 8523722 16329433) (.lf 10292796 19867582)) (.spT (.lf 8507074 16286086) (.lf 10272693 19817324))) (.lf 13868189 26781573)) (.spT (.spC (.spT (.lf 8490475 16236935) (.lf 10252649 19761283)) (.spT (.lf 8393917 16198688) (.lf 10232585 19716139))) (.lf 13841129 26686863))) (.spC (.spT (.spC (.spT (.lf 8377587 16154816) (.lf 10212678 19665424)) (.spT (.lf 8352971 16105115) (.lf 10182670 19605408))) (.lf 13800671 26585764)) (.spT (.spC (.spT (.lf 8346155 16065601) (.lf 10174360 19563037)) (.spT (.lf 8325897 16019761) (.lf 10149665 19508708))) (.lf 13773743 26498248)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) c4_B10_sub_25_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) c4_B10_sub_25_p1 c4_B10_sub_25_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) c4_B10_sub_25_p3 c4_B10_sub_25_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) c4_B10_sub_25_p5 c4_B10_sub_25_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) c4_B10_sub_25_p7 c4_B10_sub_25_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) c4_B10_sub_25_p9 c4_B10_sub_25_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) c4_B10_sub_25_p11 c4_B10_sub_25_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) c4_B10_sub_25_p13 c4_B10_sub_25_p14))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 44278474 99905968) (.lf 44278474 99905968)) (.spC (.lf 44020039 97924635) (.lf 44020039 97924635))) (.spC (.spC (.lf 43849213 96387451) (.lf 43849213 96387451)) (.spC (.lf 43763654 95189618) (.lf 43763654 95189618)))) (.spC (.spC (.spC (.lf 43806100 94213192) (.lf 43806100 94213192)) (.spC (.lf 43848921 93442410) (.lf 43848921 93442410))) (.spC (.spC (.lf 43977553 92841488) (.lf 43977553 92841488)) (.spC (.lf 44106519 92325623) (.lf 44106519 92325623))))) = true) ∧
    (evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 79112001 179628516) (.lf 79112001 179628516)) (.lf 79344001 177772516)) (.spC (.lf 79965700 175906205) (.lf 79965700 175906205))) (.spC (.spC (.lf 80905318 174485732) (.lf 80905318 174485732)) (.spC (.lf 82179417 173848682) (.lf 82179417 173848682)))) = true) ∧
    (evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 148948985 340124828) (.lf 148948985 340124828)) (.spC (.lf 151737192 338070360) (.lf 151737192 338070360))) (.spC (.spC (.lf 154730613 337454136) (.lf 154730613 337454136)) (.spC (.lf 157782499 337759325) (.lf 157782499 337759325)))) = true) ∧
    (evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 241256360 559511358) (.lf 285933463 668970262)) (.lf 289323979 668405177)) (.spC (.lf 302632882 670141120) (.lf 302632882 670141120))) = true) ∧
    (evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 471123913 1119125851) (.lf 558369082 1348144420)) (.spT (.lf 493737860 1125145768) (.lf 585170798 1353728111))) = true) ∧
    (evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 919930604 2275216256) (.lf 1080285480 2730961693)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13358738 27667742) (.lf 16601150 34411959)) (.spT (.lf 13280616 27415934) (.lf 16504067 34120711))) (.spC (.spT (.lf 13190232 27172841) (.lf 16391744 33831987)) (.spT (.lf 12973227 26692738) (.lf 16280127 33560917)))) (.spC (.spC (.spT (.lf 12898159 26591114) (.lf 16185925 33293099)) (.spT (.lf 12822805 26236629) (.lf 16091363 33025172))) (.spC (.spT (.lf 12747743 26025258) (.lf 15997168 32774063)) (.spT (.lf 12673268 25815460) (.lf 15903708 32524837))))) (.spC (.spC (.spC (.spT (.lf 12488805 25497095) (.lf 15827397 32297929)) (.spT (.lf 12415843 25305658) (.lf 15734929 32066760))) (.spC (.spT (.lf 12355170 25123359) (.lf 15658038 31851422)) (.spT (.lf 12295019 24927419) (.lf 15581806 31622726)))) (.spC (.spC (.spT (.lf 12174883 24627024) (.lf 15506319 31411039)) (.spT (.lf 12055275 24403334) (.lf 15430752 31214565))) (.spC (.spT (.lf 11996697 24166298) (.lf 15355772 31004416)) (.spT (.lf 11949926 23998391) (.lf 15295906 30809849)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11883118 23735481) (.lf 15210391 30627689)) (.spT (.lf 11836790 23569627) (.lf 15151092 30434965))) (.spC (.spT (.lf 11779083 23425803) (.lf 15077226 30257671)) (.spT (.lf 11733161 23276096) (.lf 15018446 30081329)))) (.spC (.spC (.spT (.lf 11453993 23127821) (.lf 14960317 29906715)) (.spT (.lf 11409338 22979275) (.lf 14901992 29731741))) (.spC (.spT (.lf 11364857 22628420) (.lf 14843895 29586496)) (.spT (.lf 11320549 22496402) (.lf 14786024 29427351))))) (.spC (.spC (.spC (.spT (.lf 11288130 22474983) (.lf 14743680 29270898)) (.spT (.lf 11233227 22235649) (.lf 14671969 29113135))) (.spC (.spT (.lf 11200413 22098757) (.lf 14629110 28956153)) (.spT (.lf 11156746 21982908) (.lf 14572077 28813569)))) (.spC (.spC (.spT (.lf 11004925 21757112) (.lf 14521963 28677735)) (.spT (.lf 10967329 21646096) (.lf 14472352 28543076))) (.spC (.spT (.lf 11048006 21637795) (.lf 14430048 28401881)) (.spT (.lf 10785617 21309590) (.lf 14380823 28275301))))))) = true) ∧
    (evalC4Tree fn4_B10_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10752085 21186529) (.lf 14336113 28130584)) (.spT (.spC (.lf 10720646 21095051) (.lf 10720646 21095051)) (.lf 14294194 28018801))) (.spC (.spT (.spC (.lf 10689207 21003572) (.spT (.lf 8952961 17531244) (.lf 10710084 20961818))) (.lf 14252276 27907019)) (.spT (.spC (.spT (.lf 8939834 17474915) (.lf 10694380 20900459)) (.spT (.lf 8834736 17342659) (.lf 10668360 20843214))) (.lf 14210602 27768108)))) (.spC (.spC (.spT (.spC (.spT (.lf 8817521 17289925) (.lf 10647573 20783660)) (.spT (.lf 8796036 17230983) (.lf 10621629 20716205))) (.lf 14169090 27657191)) (.spT (.spC (.spT (.lf 8774601 17180320) (.lf 10595745 20657048)) (.spT (.lf 8840081 17125026) (.lf 10575050 20594964))) (.lf 14127660 27532900))) (.spC (.spT (.spC (.spT (.lf 8740367 17077903) (.lf 10554406 20541068)) (.spT (.lf 8723280 17022771) (.lf 10533772 20479165))) (.lf 14086297 27422582)) (.spT (.spC (.spT (.lf 8702003 16969071) (.lf 10508079 20417034)) (.spT (.lf 8676434 16917450) (.lf 10477204 20355283))) (.lf 14051940 27312640))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8659808 16876359) (.lf 10457127 20307604)) (.spT (.lf 8642811 16821521) (.lf 10436602 20246031))) (.lf 14011250 27203766)) (.spT (.spC (.spT (.lf 8624214 16688459) (.lf 10414146 20186961)) (.spT (.lf 8607436 16644613) (.lf 10393885 20136308))) (.lf 13977093 27094463))) (.spC (.spT (.spC (.spT (.lf 8582276 16677522) (.lf 10363503 20078046)) (.spT (.lf 8573911 16630332) (.lf 10353402 20027542))) (.lf 13936237 26985560)) (.spT (.spC (.spT (.lf 8557182 16580566) (.lf 10333200 19971147)) (.spT (.lf 8540485 16531735) (.lf 10313038 19915701))) (.lf 13909045 26890385)))) (.spC (.spC (.spT (.spC (.spT (.lf 8523722 16329433) (.lf 10292796 19867582)) (.spT (.lf 8507074 16286086) (.lf 10272693 19817324))) (.lf 13868189 26781573)) (.spT (.spC (.spT (.lf 8490475 16236935) (.lf 10252649 19761283)) (.spT (.lf 8393917 16198688) (.lf 10232585 19716139))) (.lf 13841129 26686863))) (.spC (.spT (.spC (.spT (.lf 8377587 16154816) (.lf 10212678 19665424)) (.spT (.lf 8352971 16105115) (.lf 10182670 19605408))) (.lf 13800671 26585764)) (.spT (.spC (.spT (.lf 8346155 16065601) (.lf 10174360 19563037)) (.spT (.lf 8325897 16019761) (.lf 10149665 19508708))) (.lf 13773743 26498248)))))) = true) :=
  ⟨c4_B10_sub_17, c4_B10_sub_18, c4_B10_sub_19, c4_B10_sub_20, c4_B10_sub_21, c4_B10_sub_22, c4_B10_bot_s0_3, c4_B10_sub_24, c4_B10_sub_25⟩
