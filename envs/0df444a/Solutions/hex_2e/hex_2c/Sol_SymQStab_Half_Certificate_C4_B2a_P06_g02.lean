-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P06_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:26:09.937644+00:00
-- url     : https://prove2.me/submissions/582cb74d-0890-4a56-9128-b1ad7510f0fc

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_123_p0 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17302786 17302786) (.lf 19340537 20511236)) (.spT (.lf 17275874 17275874) (.lf 19312164 20482864))) (.spC (.lf 29968810 31872581) (.lf 29968810 31872581))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p1 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17249235 17249235) (.lf 19300723 20468724)) (.spT (.lf 17222864 17222864) (.lf 19272533 20431137))) (.lf 30021175 31804093)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p2 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17196761 17196761) (.lf 19253721 20410007)) (.spT (.lf 17170921 17170921) (.lf 19244334 20381845))) (.lf 29991871 31762474)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p3 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17145343 17145343) (.lf 19225549 20358134)) (.spT (.lf 17120023 17120023) (.lf 19197414 20329999))) (.lf 29962597 31708898)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p4 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17094960 17094960) (.lf 19177531 20307955)) (.spT (.lf 17070150 17070150) (.lf 19158840 20279917))) (.lf 29981435 31715539)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p5 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17045592 17045592) (.lf 19140139 20257644)) (.spT (.lf 17021283 17021283) (.lf 19121466 20229634))) (.lf 29952170 31721931)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p6 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16997220 16997220) (.lf 19110759 20208609)) (.spT (.lf 16973401 16973401) (.lf 19092150 20180696))) (.lf 29970826 31680413)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p7 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16949824 16949824) (.lf 19073529 20156898)) (.spT (.lf 16926486 16926486) (.lf 19064229 20138299))) (.lf 29956191 31641700)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p8 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16903385 16903385) (.lf 19045484 20117194)) (.spT (.lf 16880520 16880520) (.lf 19026903 20089322))) (.lf 29926737 31599994)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p9 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16857888 16857888) (.lf 19008331 20068403)) (.spT (.lf 16835486 16835486) (.lf 18989768 20040558))) (.spC (.lf 29993045 31558557) (.lf 29993045 31558557))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p10 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16813313 16813313) (.lf 18977415 20019773)) (.spT (.lf 16791366 16791366) (.lf 18958954 20001313))) (.spC (.lf 29978393 31531866) (.lf 29978393 31531866))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p11 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16769644 16769644) (.lf 18931250 19968360)) (.spT (.lf 16748144 16748144) (.lf 18931250 19968360))) (.spC (.lf 29963762 31493285) (.lf 29963762 31493285))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p12 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16726864 16726864) (.lf 18912798 19938332)) (.spT (.lf 16705804 16705804) (.lf 18912798 19919899))) (.spC (.lf 29905325 31554992) (.lf 29905325 31554992))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p13 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16684959 16684959) (.lf 22395251 22395251)) (.spT (.lf 16664329 16664329) (.lf 22381262 22381262))) (.spC (.spT (.lf 28105543 28105543) (.lf 29919941 31528315)) (.spT (.lf 28098194 28098194) (.lf 29919941 31528315)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p14 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16643912 16643912) (.lf 22367510 22367510)) (.spT (.lf 16623706 16623706) (.lf 22353996 22353996))) (.spC (.spT (.lf 28091109 28091109) (.lf 29905346 31516268)) (.spT (.lf 28084286 28084286) (.lf 29905346 31501666)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_123_p15 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16603708 16603708) (.lf 22340716 22340716)) (.spT (.lf 16583918 16583918) (.lf 22327668 22327668))) (.spC (.spT (.lf 28077723 28077723) (.lf 29919941 31504219)) (.spT (.lf 28071418 28071418) (.lf 29919941 31504219)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_123 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17302786 17302786) (.lf 19340537 20511236)) (.spT (.lf 17275874 17275874) (.lf 19312164 20482864))) (.spC (.lf 29968810 31872581) (.lf 29968810 31872581))) (.spT (.spC (.spT (.lf 17249235 17249235) (.lf 19300723 20468724)) (.spT (.lf 17222864 17222864) (.lf 19272533 20431137))) (.lf 30021175 31804093))) (.spC (.spT (.spC (.spT (.lf 17196761 17196761) (.lf 19253721 20410007)) (.spT (.lf 17170921 17170921) (.lf 19244334 20381845))) (.lf 29991871 31762474)) (.spT (.spC (.spT (.lf 17145343 17145343) (.lf 19225549 20358134)) (.spT (.lf 17120023 17120023) (.lf 19197414 20329999))) (.lf 29962597 31708898)))) (.spC (.spC (.spT (.spC (.spT (.lf 17094960 17094960) (.lf 19177531 20307955)) (.spT (.lf 17070150 17070150) (.lf 19158840 20279917))) (.lf 29981435 31715539)) (.spT (.spC (.spT (.lf 17045592 17045592) (.lf 19140139 20257644)) (.spT (.lf 17021283 17021283) (.lf 19121466 20229634))) (.lf 29952170 31721931))) (.spC (.spT (.spC (.spT (.lf 16997220 16997220) (.lf 19110759 20208609)) (.spT (.lf 16973401 16973401) (.lf 19092150 20180696))) (.lf 29970826 31680413)) (.spT (.spC (.spT (.lf 16949824 16949824) (.lf 19073529 20156898)) (.spT (.lf 16926486 16926486) (.lf 19064229 20138299))) (.lf 29956191 31641700))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16903385 16903385) (.lf 19045484 20117194)) (.spT (.lf 16880520 16880520) (.lf 19026903 20089322))) (.lf 29926737 31599994)) (.spT (.spC (.spT (.lf 16857888 16857888) (.lf 19008331 20068403)) (.spT (.lf 16835486 16835486) (.lf 18989768 20040558))) (.spC (.lf 29993045 31558557) (.lf 29993045 31558557)))) (.spC (.spT (.spC (.spT (.lf 16813313 16813313) (.lf 18977415 20019773)) (.spT (.lf 16791366 16791366) (.lf 18958954 20001313))) (.spC (.lf 29978393 31531866) (.lf 29978393 31531866))) (.spT (.spC (.spT (.lf 16769644 16769644) (.lf 18931250 19968360)) (.spT (.lf 16748144 16748144) (.lf 18931250 19968360))) (.spC (.lf 29963762 31493285) (.lf 29963762 31493285))))) (.spC (.spC (.spT (.spC (.spT (.lf 16726864 16726864) (.lf 18912798 19938332)) (.spT (.lf 16705804 16705804) (.lf 18912798 19919899))) (.spC (.lf 29905325 31554992) (.lf 29905325 31554992))) (.spT (.spC (.spT (.lf 16684959 16684959) (.lf 22395251 22395251)) (.spT (.lf 16664329 16664329) (.lf 22381262 22381262))) (.spC (.spT (.lf 28105543 28105543) (.lf 29919941 31528315)) (.spT (.lf 28098194 28098194) (.lf 29919941 31528315))))) (.spC (.spT (.spC (.spT (.lf 16643912 16643912) (.lf 22367510 22367510)) (.spT (.lf 16623706 16623706) (.lf 22353996 22353996))) (.spC (.spT (.lf 28091109 28091109) (.lf 29905346 31516268)) (.spT (.lf 28084286 28084286) (.lf 29905346 31501666)))) (.spT (.spC (.spT (.lf 16603708 16603708) (.lf 22340716 22340716)) (.spT (.lf 16583918 16583918) (.lf 22327668 22327668))) (.spC (.spT (.lf 28077723 28077723) (.lf 29919941 31504219)) (.spT (.lf 28071418 28071418) (.lf 29919941 31504219)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) c4_B2a_sub_123_p0 c4_B2a_sub_123_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B2a_sub_123_p2 c4_B2a_sub_123_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B2a_sub_123_p4 c4_B2a_sub_123_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) c4_B2a_sub_123_p6 c4_B2a_sub_123_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) c4_B2a_sub_123_p8 c4_B2a_sub_123_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) c4_B2a_sub_123_p10 c4_B2a_sub_123_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) c4_B2a_sub_123_p12 c4_B2a_sub_123_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) c4_B2a_sub_123_p14 c4_B2a_sub_123_p15))))

private theorem c4_B2a_sub_124_p0 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16564334 16564334) (.lf 22314852 22314852)) (.spT (.lf 16544953 16544953) (.lf 22302264 22302264))) (.spC (.spT (.lf 28065370 28065370) (.lf 29906015 31487971)) (.spT (.lf 28059576 28059576) (.lf 29906015 31487971)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_124_p1 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16525774 16525774) (.lf 22289904 22289904)) (.spT (.lf 16506795 16506795) (.lf 22277770 22277770))) (.spC (.spT (.lf 28054035 28054035) (.lf 29920582 31468950)) (.spT (.lf 28048745 28048745) (.lf 29920582 31468950)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_124_p2 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15964779 16773556) (.lf 22265860 22265860)) (.spT (.lf 15949127 16758048) (.lf 22254171 22254171))) (.spC (.spT (.lf 28043704 28043704) (.lf 29935127 31471476)) (.spT (.lf 28038911 28038911) (.lf 29935127 31471476)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_124_p3 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15941340 16738590) (.lf 22242704 22242704)) (.spT (.lf 15904777 16702028) (.lf 22231455 22231455))) (.spC (.spT (.lf 28034364 28034364) (.lf 29920511 31459402)) (.spT (.lf 28030061 28030061) (.lf 29920511 31444835)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_124_p4 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15886582 16675447) (.lf 22220424 22220424)) (.spT (.lf 15878822 16658623) (.lf 22209608 22209608))) (.spC (.spT (.lf 28026000 28026000) (.lf 29928133 31447469)) (.spT (.lf 28022181 28022181) (.lf 29928133 31432863)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_124_p5 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15834575 16611712) (.lf 22199006 22199006)) (.spT (.lf 15826832 16594906) (.lf 22188618 22188618))) (.spC (.spT (.lf 28018600 28018600) (.lf 29942739 31435598)) (.spT (.lf 28015258 28015258) (.lf 29942739 31435598)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_124_p6 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15819104 16584647) (.lf 22178440 22178440)) (.spT (.lf 15819104 16602836) (.lf 22168471 22168471))) (.spC (.spT (.lf 28012151 28012151) (.lf 29949902 31430745)) (.spT (.lf 28009280 28009280) (.lf 29949902 31430745)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_124_p7 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15800404 16560557) (.lf 22158711 22158711)) (.spT (.lf 15785004 16545299) (.lf 22149158 22149158))) (.spC (.spT (.lf 28006641 28006641) (.lf 29964547 31421661)) (.spT (.lf 28004234 28004234) (.lf 29964547 31421661)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_124 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16564334 16564334) (.lf 22314852 22314852)) (.spT (.lf 16544953 16544953) (.lf 22302264 22302264))) (.spC (.spT (.lf 28065370 28065370) (.lf 29906015 31487971)) (.spT (.lf 28059576 28059576) (.lf 29906015 31487971)))) (.spT (.spC (.spT (.lf 16525774 16525774) (.lf 22289904 22289904)) (.spT (.lf 16506795 16506795) (.lf 22277770 22277770))) (.spC (.spT (.lf 28054035 28054035) (.lf 29920582 31468950)) (.spT (.lf 28048745 28048745) (.lf 29920582 31468950))))) (.spC (.spT (.spC (.spT (.lf 15964779 16773556) (.lf 22265860 22265860)) (.spT (.lf 15949127 16758048) (.lf 22254171 22254171))) (.spC (.spT (.lf 28043704 28043704) (.lf 29935127 31471476)) (.spT (.lf 28038911 28038911) (.lf 29935127 31471476)))) (.spT (.spC (.spT (.lf 15941340 16738590) (.lf 22242704 22242704)) (.spT (.lf 15904777 16702028) (.lf 22231455 22231455))) (.spC (.spT (.lf 28034364 28034364) (.lf 29920511 31459402)) (.spT (.lf 28030061 28030061) (.lf 29920511 31444835)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15886582 16675447) (.lf 22220424 22220424)) (.spT (.lf 15878822 16658623) (.lf 22209608 22209608))) (.spC (.spT (.lf 28026000 28026000) (.lf 29928133 31447469)) (.spT (.lf 28022181 28022181) (.lf 29928133 31432863)))) (.spT (.spC (.spT (.lf 15834575 16611712) (.lf 22199006 22199006)) (.spT (.lf 15826832 16594906) (.lf 22188618 22188618))) (.spC (.spT (.lf 28018600 28018600) (.lf 29942739 31435598)) (.spT (.lf 28015258 28015258) (.lf 29942739 31435598))))) (.spC (.spT (.spC (.spT (.lf 15819104 16584647) (.lf 22178440 22178440)) (.spT (.lf 15819104 16602836) (.lf 22168471 22168471))) (.spC (.spT (.lf 28012151 28012151) (.lf 29949902 31430745)) (.spT (.lf 28009280 28009280) (.lf 29949902 31430745)))) (.spT (.spC (.spT (.lf 15800404 16560557) (.lf 22158711 22158711)) (.spT (.lf 15785004 16545299) (.lf 22149158 22149158))) (.spC (.spT (.lf 28006641 28006641) (.lf 29964547 31421661)) (.spT (.lf 28004234 28004234) (.lf 29964547 31421661))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) c4_B2a_sub_124_p0 c4_B2a_sub_124_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) c4_B2a_sub_124_p2 c4_B2a_sub_124_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) c4_B2a_sub_124_p4 c4_B2a_sub_124_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) c4_B2a_sub_124_p6 c4_B2a_sub_124_p7)))

private theorem c4_B2a_sub_125_p0 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15777293 16528646) (.lf 22139810 22139810)) (.spT (.lf 15769597 16511941) (.lf 22130665 22130665))) (.spC (.spT (.lf 28002058 28002058) (.lf 29964547 31421459)) (.spT (.lf 28000111 28000111) (.lf 29964547 31406820)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p1 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15761901 16498757) (.lf 22121723 22121723)) (.spT (.lf 15754204 16482053) (.lf 22112982 22112982))) (.spC (.spT (.lf 27998390 27998390) (.lf 29979185 31412379)) (.spT (.lf 27996896 27996896) (.lf 29979185 31412379)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p2 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15746504 16471644) (.lf 22104441 22104441)) (.spT (.spC (.lf 15738808 16454939) (.lf 15738808 16454939)) (.lf 22096098 22096098))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p3 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27995627 27995627) (.lf 29993816 31415151)) (.spT (.lf 27994581 27994581) (.lf 29993816 31415151))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p4 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15731112 16444540) (.lf 15700387 16413816)) (.lf 22087952 22087952)) (.spT (.spC (.lf 15692698 16406269) (.lf 15677351 16398595)) (.lf 22080002 22080002))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p5 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27993758 27993758) (.lf 29993816 31403298)) (.spT (.lf 27993155 27993155) (.lf 30008455 31403298))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p6 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15641600 16379607) (.lf 22072246 22072246)) (.spT (.spC (.lf 15633963 16372023) (.lf 15633963 16372023)) (.lf 22064684 22064684))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p7 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27992771 27992771) (.lf 30011959 31409432)) (.spT (.lf 27992606 27992606) (.lf 30026614 31409432))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p8 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 15632068 16360510) (.spT (.lf 14633995 14633995) (.lf 15647334 16345245))) (.lf 22057313 22057313)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p9 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14625751 14625751) (.lf 15639708 16336288)) (.spT (.lf 14617546 14617546) (.lf 15632079 16328658))) (.lf 22050133 22050133)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p10 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27992658 27992658) (.lf 30030017 31412256)) (.spT (.lf 27992925 27992925) (.lf 30030017 31397579))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p11 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14609381 14609381) (.lf 15624458 16318276)) (.spT (.lf 14601255 14601255) (.lf 15616832 16310651))) (.lf 22043143 22043143)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p12 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14593169 14593169) (.lf 15609207 16303599)) (.spT (.lf 14585121 14585121) (.lf 15609207 16295974))) (.lf 22036342 22036342)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p13 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27993407 27993407) (.lf 30044694 31403783)) (.spT (.lf 27994103 27994103) (.lf 30044694 31403783))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p14 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14577113 14577113) (.lf 15601596 16292425)) (.spT (.lf 14569143 14569143) (.lf 15593978 16277189))) (.lf 22029727 22029727)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p15 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14561211 14561211) (.lf 15586364 16268227)) (.spT (.lf 14553319 14553319) (.lf 15586364 16268227))) (.lf 22023299 22023299)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_125_p16 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27995011 27995011) (.lf 30059372 31406607)) (.spT (.lf 27996130 27996130) (.lf 30074049 31406607))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_125 :
    evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15777293 16528646) (.lf 22139810 22139810)) (.spT (.lf 15769597 16511941) (.lf 22130665 22130665))) (.spC (.spT (.lf 28002058 28002058) (.lf 29964547 31421459)) (.spT (.lf 28000111 28000111) (.lf 29964547 31406820)))) (.spT (.spC (.spT (.lf 15761901 16498757) (.lf 22121723 22121723)) (.spT (.lf 15754204 16482053) (.lf 22112982 22112982))) (.spC (.spT (.lf 27998390 27998390) (.lf 29979185 31412379)) (.spT (.lf 27996896 27996896) (.lf 29979185 31412379))))) (.spC (.spT (.spC (.spT (.lf 15746504 16471644) (.lf 22104441 22104441)) (.spT (.spC (.lf 15738808 16454939) (.lf 15738808 16454939)) (.lf 22096098 22096098))) (.spC (.spT (.lf 27995627 27995627) (.lf 29993816 31415151)) (.spT (.lf 27994581 27994581) (.lf 29993816 31415151)))) (.spT (.spC (.spT (.spC (.lf 15731112 16444540) (.lf 15700387 16413816)) (.lf 22087952 22087952)) (.spT (.spC (.lf 15692698 16406269) (.lf 15677351 16398595)) (.lf 22080002 22080002))) (.spC (.spT (.lf 27993758 27993758) (.lf 29993816 31403298)) (.spT (.lf 27993155 27993155) (.lf 30008455 31403298)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15641600 16379607) (.lf 22072246 22072246)) (.spT (.spC (.lf 15633963 16372023) (.lf 15633963 16372023)) (.lf 22064684 22064684))) (.spC (.spT (.lf 27992771 27992771) (.lf 30011959 31409432)) (.spT (.lf 27992606 27992606) (.lf 30026614 31409432)))) (.spT (.spC (.spT (.spC (.lf 15632068 16360510) (.spT (.lf 14633995 14633995) (.lf 15647334 16345245))) (.lf 22057313 22057313)) (.spT (.spC (.spT (.lf 14625751 14625751) (.lf 15639708 16336288)) (.spT (.lf 14617546 14617546) (.lf 15632079 16328658))) (.lf 22050133 22050133))) (.spC (.spT (.lf 27992658 27992658) (.lf 30030017 31412256)) (.spT (.lf 27992925 27992925) (.lf 30030017 31397579))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14609381 14609381) (.lf 15624458 16318276)) (.spT (.lf 14601255 14601255) (.lf 15616832 16310651))) (.lf 22043143 22043143)) (.spT (.spC (.spT (.lf 14593169 14593169) (.lf 15609207 16303599)) (.spT (.lf 14585121 14585121) (.lf 15609207 16295974))) (.lf 22036342 22036342))) (.spC (.spT (.lf 27993407 27993407) (.lf 30044694 31403783)) (.spT (.lf 27994103 27994103) (.lf 30044694 31403783)))) (.spT (.spC (.spT (.spC (.spT (.lf 14577113 14577113) (.lf 15601596 16292425)) (.spT (.lf 14569143 14569143) (.lf 15593978 16277189))) (.lf 22029727 22029727)) (.spT (.spC (.spT (.lf 14561211 14561211) (.lf 15586364 16268227)) (.spT (.lf 14553319 14553319) (.lf 15586364 16268227))) (.lf 22023299 22023299))) (.spC (.spT (.lf 27995011 27995011) (.lf 30059372 31406607)) (.spT (.lf 27996130 27996130) (.lf 30074049 31406607))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) c4_B2a_sub_125_p0 c4_B2a_sub_125_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_125_p2 c4_B2a_sub_125_p3) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_125_p4 c4_B2a_sub_125_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_125_p6 c4_B2a_sub_125_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩) (by decide +kernel) c4_B2a_sub_125_p8 c4_B2a_sub_125_p9) c4_B2a_sub_125_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩) (by decide +kernel) c4_B2a_sub_125_p11 c4_B2a_sub_125_p12) c4_B2a_sub_125_p13) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩) (by decide +kernel) c4_B2a_sub_125_p14 c4_B2a_sub_125_p15) c4_B2a_sub_125_p16))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17302786 17302786) (.lf 19340537 20511236)) (.spT (.lf 17275874 17275874) (.lf 19312164 20482864))) (.spC (.lf 29968810 31872581) (.lf 29968810 31872581))) (.spT (.spC (.spT (.lf 17249235 17249235) (.lf 19300723 20468724)) (.spT (.lf 17222864 17222864) (.lf 19272533 20431137))) (.lf 30021175 31804093))) (.spC (.spT (.spC (.spT (.lf 17196761 17196761) (.lf 19253721 20410007)) (.spT (.lf 17170921 17170921) (.lf 19244334 20381845))) (.lf 29991871 31762474)) (.spT (.spC (.spT (.lf 17145343 17145343) (.lf 19225549 20358134)) (.spT (.lf 17120023 17120023) (.lf 19197414 20329999))) (.lf 29962597 31708898)))) (.spC (.spC (.spT (.spC (.spT (.lf 17094960 17094960) (.lf 19177531 20307955)) (.spT (.lf 17070150 17070150) (.lf 19158840 20279917))) (.lf 29981435 31715539)) (.spT (.spC (.spT (.lf 17045592 17045592) (.lf 19140139 20257644)) (.spT (.lf 17021283 17021283) (.lf 19121466 20229634))) (.lf 29952170 31721931))) (.spC (.spT (.spC (.spT (.lf 16997220 16997220) (.lf 19110759 20208609)) (.spT (.lf 16973401 16973401) (.lf 19092150 20180696))) (.lf 29970826 31680413)) (.spT (.spC (.spT (.lf 16949824 16949824) (.lf 19073529 20156898)) (.spT (.lf 16926486 16926486) (.lf 19064229 20138299))) (.lf 29956191 31641700))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16903385 16903385) (.lf 19045484 20117194)) (.spT (.lf 16880520 16880520) (.lf 19026903 20089322))) (.lf 29926737 31599994)) (.spT (.spC (.spT (.lf 16857888 16857888) (.lf 19008331 20068403)) (.spT (.lf 16835486 16835486) (.lf 18989768 20040558))) (.spC (.lf 29993045 31558557) (.lf 29993045 31558557)))) (.spC (.spT (.spC (.spT (.lf 16813313 16813313) (.lf 18977415 20019773)) (.spT (.lf 16791366 16791366) (.lf 18958954 20001313))) (.spC (.lf 29978393 31531866) (.lf 29978393 31531866))) (.spT (.spC (.spT (.lf 16769644 16769644) (.lf 18931250 19968360)) (.spT (.lf 16748144 16748144) (.lf 18931250 19968360))) (.spC (.lf 29963762 31493285) (.lf 29963762 31493285))))) (.spC (.spC (.spT (.spC (.spT (.lf 16726864 16726864) (.lf 18912798 19938332)) (.spT (.lf 16705804 16705804) (.lf 18912798 19919899))) (.spC (.lf 29905325 31554992) (.lf 29905325 31554992))) (.spT (.spC (.spT (.lf 16684959 16684959) (.lf 22395251 22395251)) (.spT (.lf 16664329 16664329) (.lf 22381262 22381262))) (.spC (.spT (.lf 28105543 28105543) (.lf 29919941 31528315)) (.spT (.lf 28098194 28098194) (.lf 29919941 31528315))))) (.spC (.spT (.spC (.spT (.lf 16643912 16643912) (.lf 22367510 22367510)) (.spT (.lf 16623706 16623706) (.lf 22353996 22353996))) (.spC (.spT (.lf 28091109 28091109) (.lf 29905346 31516268)) (.spT (.lf 28084286 28084286) (.lf 29905346 31501666)))) (.spT (.spC (.spT (.lf 16603708 16603708) (.lf 22340716 22340716)) (.spT (.lf 16583918 16583918) (.lf 22327668 22327668))) (.spC (.spT (.lf 28077723 28077723) (.lf 29919941 31504219)) (.spT (.lf 28071418 28071418) (.lf 29919941 31504219)))))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16564334 16564334) (.lf 22314852 22314852)) (.spT (.lf 16544953 16544953) (.lf 22302264 22302264))) (.spC (.spT (.lf 28065370 28065370) (.lf 29906015 31487971)) (.spT (.lf 28059576 28059576) (.lf 29906015 31487971)))) (.spT (.spC (.spT (.lf 16525774 16525774) (.lf 22289904 22289904)) (.spT (.lf 16506795 16506795) (.lf 22277770 22277770))) (.spC (.spT (.lf 28054035 28054035) (.lf 29920582 31468950)) (.spT (.lf 28048745 28048745) (.lf 29920582 31468950))))) (.spC (.spT (.spC (.spT (.lf 15964779 16773556) (.lf 22265860 22265860)) (.spT (.lf 15949127 16758048) (.lf 22254171 22254171))) (.spC (.spT (.lf 28043704 28043704) (.lf 29935127 31471476)) (.spT (.lf 28038911 28038911) (.lf 29935127 31471476)))) (.spT (.spC (.spT (.lf 15941340 16738590) (.lf 22242704 22242704)) (.spT (.lf 15904777 16702028) (.lf 22231455 22231455))) (.spC (.spT (.lf 28034364 28034364) (.lf 29920511 31459402)) (.spT (.lf 28030061 28030061) (.lf 29920511 31444835)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15886582 16675447) (.lf 22220424 22220424)) (.spT (.lf 15878822 16658623) (.lf 22209608 22209608))) (.spC (.spT (.lf 28026000 28026000) (.lf 29928133 31447469)) (.spT (.lf 28022181 28022181) (.lf 29928133 31432863)))) (.spT (.spC (.spT (.lf 15834575 16611712) (.lf 22199006 22199006)) (.spT (.lf 15826832 16594906) (.lf 22188618 22188618))) (.spC (.spT (.lf 28018600 28018600) (.lf 29942739 31435598)) (.spT (.lf 28015258 28015258) (.lf 29942739 31435598))))) (.spC (.spT (.spC (.spT (.lf 15819104 16584647) (.lf 22178440 22178440)) (.spT (.lf 15819104 16602836) (.lf 22168471 22168471))) (.spC (.spT (.lf 28012151 28012151) (.lf 29949902 31430745)) (.spT (.lf 28009280 28009280) (.lf 29949902 31430745)))) (.spT (.spC (.spT (.lf 15800404 16560557) (.lf 22158711 22158711)) (.spT (.lf 15785004 16545299) (.lf 22149158 22149158))) (.spC (.spT (.lf 28006641 28006641) (.lf 29964547 31421661)) (.spT (.lf 28004234 28004234) (.lf 29964547 31421661))))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15777293 16528646) (.lf 22139810 22139810)) (.spT (.lf 15769597 16511941) (.lf 22130665 22130665))) (.spC (.spT (.lf 28002058 28002058) (.lf 29964547 31421459)) (.spT (.lf 28000111 28000111) (.lf 29964547 31406820)))) (.spT (.spC (.spT (.lf 15761901 16498757) (.lf 22121723 22121723)) (.spT (.lf 15754204 16482053) (.lf 22112982 22112982))) (.spC (.spT (.lf 27998390 27998390) (.lf 29979185 31412379)) (.spT (.lf 27996896 27996896) (.lf 29979185 31412379))))) (.spC (.spT (.spC (.spT (.lf 15746504 16471644) (.lf 22104441 22104441)) (.spT (.spC (.lf 15738808 16454939) (.lf 15738808 16454939)) (.lf 22096098 22096098))) (.spC (.spT (.lf 27995627 27995627) (.lf 29993816 31415151)) (.spT (.lf 27994581 27994581) (.lf 29993816 31415151)))) (.spT (.spC (.spT (.spC (.lf 15731112 16444540) (.lf 15700387 16413816)) (.lf 22087952 22087952)) (.spT (.spC (.lf 15692698 16406269) (.lf 15677351 16398595)) (.lf 22080002 22080002))) (.spC (.spT (.lf 27993758 27993758) (.lf 29993816 31403298)) (.spT (.lf 27993155 27993155) (.lf 30008455 31403298)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15641600 16379607) (.lf 22072246 22072246)) (.spT (.spC (.lf 15633963 16372023) (.lf 15633963 16372023)) (.lf 22064684 22064684))) (.spC (.spT (.lf 27992771 27992771) (.lf 30011959 31409432)) (.spT (.lf 27992606 27992606) (.lf 30026614 31409432)))) (.spT (.spC (.spT (.spC (.lf 15632068 16360510) (.spT (.lf 14633995 14633995) (.lf 15647334 16345245))) (.lf 22057313 22057313)) (.spT (.spC (.spT (.lf 14625751 14625751) (.lf 15639708 16336288)) (.spT (.lf 14617546 14617546) (.lf 15632079 16328658))) (.lf 22050133 22050133))) (.spC (.spT (.lf 27992658 27992658) (.lf 30030017 31412256)) (.spT (.lf 27992925 27992925) (.lf 30030017 31397579))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14609381 14609381) (.lf 15624458 16318276)) (.spT (.lf 14601255 14601255) (.lf 15616832 16310651))) (.lf 22043143 22043143)) (.spT (.spC (.spT (.lf 14593169 14593169) (.lf 15609207 16303599)) (.spT (.lf 14585121 14585121) (.lf 15609207 16295974))) (.lf 22036342 22036342))) (.spC (.spT (.lf 27993407 27993407) (.lf 30044694 31403783)) (.spT (.lf 27994103 27994103) (.lf 30044694 31403783)))) (.spT (.spC (.spT (.spC (.spT (.lf 14577113 14577113) (.lf 15601596 16292425)) (.spT (.lf 14569143 14569143) (.lf 15593978 16277189))) (.lf 22029727 22029727)) (.spT (.spC (.spT (.lf 14561211 14561211) (.lf 15586364 16268227)) (.spT (.lf 14553319 14553319) (.lf 15586364 16268227))) (.lf 22023299 22023299))) (.spC (.spT (.lf 27995011 27995011) (.lf 30059372 31406607)) (.spT (.lf 27996130 27996130) (.lf 30074049 31406607))))))) = true) :=
  ⟨c4_B2a_sub_123, c4_B2a_sub_124, c4_B2a_sub_125⟩
