-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:17:32.320623+00:00
-- url     : https://prove2.me/submissions/d8848d26-03ba-4084-be66-13baeaccb4a5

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_16_p0 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14199723 14199723) (.lf 14729895 18070645)) (.spT (.lf 14133111 14133111) (.lf 14657971 17984337))) (.lf 18667589 22942916)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p1 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14067329 14067329) (.lf 14599721 17910468)) (.spT (.lf 14002362 14002362) (.lf 14549916 17846434))) (.lf 18558422 22797359)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p2 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13938194 13938194) (.lf 14493252 17772341)) (.spT (.lf 13874810 13874810) (.lf 14436610 17701538))) (.lf 18468085 22670845)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p3 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13812197 13812197) (.lf 14385922 17634371)) (.spT (.lf 13750341 13750341) (.lf 14329891 17564332))) (.lf 18360190 22526985)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p4 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13689227 13689227) (.lf 14287869 17503801)) (.spT (.lf 13628843 13628843) (.lf 14232111 17434104))) (.lf 18270630 22402101)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p5 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13569175 13569175) (.lf 14176680 17366312)) (.spT (.lf 13510210 13510210) (.lf 14121248 17297022))) (.lf 18163888 22277569)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p6 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13451937 13451937) (.lf 14080265 17239046)) (.spT (.lf 13394343 13394343) (.lf 14025103 17170092))) (.lf 18075696 22154037)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p7 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13337416 13337416) (.lf 13984268 17112324)) (.spT (.lf 13281146 13281146) (.lf 13929374 17043706))) (.lf 17987693 22030834)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p8 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13225519 13225519) (.lf 13885444 16986969)) (.spT (.lf 13170526 13170526) (.lf 13838169 16926187))) (.lf 17883042 21908517)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p9 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13116156 13116156) (.lf 13790893 16862061)) (.spT (.lf 13062398 13062398) (.lf 13750569 16808296))) (.lf 17795892 21786508)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p10 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13009242 13009242) (.lf 13697090 16750601)) (.spT (.lf 12956677 12956677) (.lf 13656923 16690350))) (.lf 17726681 21682673)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p11 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12904695 12904695) (.lf 13617068 16631969)) (.spT (.lf 12853285 12853285) (.lf 13577136 16578725))) (.lf 17623117 21561849)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p12 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12802438 12802438) (.lf 13523966 16521288)) (.spT (.lf 12752144 12752144) (.lf 13484189 16468252))) (.lf 17554102 21458379)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p13 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12702395 12702395) (.lf 13439732 16410782)) (.spT (.lf 12653183 12653183) (.lf 13394018 16352008))) (.lf 17468639 21355823)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p14 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12604497 12604497) (.lf 13361289 16306711)) (.spT (.lf 12556330 12556330) (.lf 13315798 16248223))) (.lf 23902957 23902957)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_16_p15 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12508674 12508674) (.lf 13276825 16193514)) (.spT (.lf 12461520 12461520) (.lf 13231468 16141677))) (.lf 23819609 23819609)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_16 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14199723 14199723) (.lf 14729895 18070645)) (.spT (.lf 14133111 14133111) (.lf 14657971 17984337))) (.lf 18667589 22942916)) (.spT (.spC (.spT (.lf 14067329 14067329) (.lf 14599721 17910468)) (.spT (.lf 14002362 14002362) (.lf 14549916 17846434))) (.lf 18558422 22797359))) (.spC (.spT (.spC (.spT (.lf 13938194 13938194) (.lf 14493252 17772341)) (.spT (.lf 13874810 13874810) (.lf 14436610 17701538))) (.lf 18468085 22670845)) (.spT (.spC (.spT (.lf 13812197 13812197) (.lf 14385922 17634371)) (.spT (.lf 13750341 13750341) (.lf 14329891 17564332))) (.lf 18360190 22526985)))) (.spC (.spC (.spT (.spC (.spT (.lf 13689227 13689227) (.lf 14287869 17503801)) (.spT (.lf 13628843 13628843) (.lf 14232111 17434104))) (.lf 18270630 22402101)) (.spT (.spC (.spT (.lf 13569175 13569175) (.lf 14176680 17366312)) (.spT (.lf 13510210 13510210) (.lf 14121248 17297022))) (.lf 18163888 22277569))) (.spC (.spT (.spC (.spT (.lf 13451937 13451937) (.lf 14080265 17239046)) (.spT (.lf 13394343 13394343) (.lf 14025103 17170092))) (.lf 18075696 22154037)) (.spT (.spC (.spT (.lf 13337416 13337416) (.lf 13984268 17112324)) (.spT (.lf 13281146 13281146) (.lf 13929374 17043706))) (.lf 17987693 22030834))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13225519 13225519) (.lf 13885444 16986969)) (.spT (.lf 13170526 13170526) (.lf 13838169 16926187))) (.lf 17883042 21908517)) (.spT (.spC (.spT (.lf 13116156 13116156) (.lf 13790893 16862061)) (.spT (.lf 13062398 13062398) (.lf 13750569 16808296))) (.lf 17795892 21786508))) (.spC (.spT (.spC (.spT (.lf 13009242 13009242) (.lf 13697090 16750601)) (.spT (.lf 12956677 12956677) (.lf 13656923 16690350))) (.lf 17726681 21682673)) (.spT (.spC (.spT (.lf 12904695 12904695) (.lf 13617068 16631969)) (.spT (.lf 12853285 12853285) (.lf 13577136 16578725))) (.lf 17623117 21561849)))) (.spC (.spC (.spT (.spC (.spT (.lf 12802438 12802438) (.lf 13523966 16521288)) (.spT (.lf 12752144 12752144) (.lf 13484189 16468252))) (.lf 17554102 21458379)) (.spT (.spC (.spT (.lf 12702395 12702395) (.lf 13439732 16410782)) (.spT (.lf 12653183 12653183) (.lf 13394018 16352008))) (.lf 17468639 21355823))) (.spC (.spT (.spC (.spT (.lf 12604497 12604497) (.lf 13361289 16306711)) (.spT (.lf 12556330 12556330) (.lf 13315798 16248223))) (.lf 23902957 23902957)) (.spT (.spC (.spT (.lf 12508674 12508674) (.lf 13276825 16193514)) (.spT (.lf 12461520 12461520) (.lf 13231468 16141677))) (.lf 23819609 23819609)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩) (by decide +kernel) c4_B2b_sub_16_p0 c4_B2b_sub_16_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩) (by decide +kernel) c4_B2b_sub_16_p2 c4_B2b_sub_16_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩) (by decide +kernel) c4_B2b_sub_16_p4 c4_B2b_sub_16_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩) (by decide +kernel) c4_B2b_sub_16_p6 c4_B2b_sub_16_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩) (by decide +kernel) c4_B2b_sub_16_p8 c4_B2b_sub_16_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩) (by decide +kernel) c4_B2b_sub_16_p10 c4_B2b_sub_16_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩) (by decide +kernel) c4_B2b_sub_16_p12 c4_B2b_sub_16_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩) (by decide +kernel) c4_B2b_sub_16_p14 c4_B2b_sub_16_p15))))

private theorem c4_B2b_sub_17_p0 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12414862 12414862) (.lf 13197996 16098757)) (.spT (.lf 12368689 12368689) (.lf 13159292 16047152))) (.lf 23738219 23738219)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p1 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12322997 12322997) (.lf 13114090 15991929)) (.spT (.lf 12277776 12277776) (.lf 13088675 15941099))) (.lf 23658725 23658725)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p2 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12233019 12233019) (.lf 13037565 15889364)) (.spT (.lf 12188720 12188720) (.lf 12999220 15844627))) (.lf 23581067 23581067)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p3 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12144872 12144872) (.lf 12955036 15783186)) (.spT (.lf 12101467 12101467) (.lf 12929832 15745380))) (.lf 23505190 23505190)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p4 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12058500 12058500) (.lf 12899092 15705276)) (.spT (.lf 12015962 12015962) (.lf 12855132 15655036))) (.lf 23431037 23431037)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p5 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11973849 11973849) (.lf 12817508 15611110)) (.spT (.lf 11932154 11932154) (.lf 12786245 15561090))) (.lf 23358557 23358557)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p6 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11890869 11890869) (.lf 12748812 15517433)) (.spT (.lf 11849991 11849991) (.lf 12711462 15467633))) (.lf 23287699 23287699)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p7 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11809512 11809512) (.lf 12683061 15433827)) (.spT (.lf 11769426 11769426) (.lf 12646012 15384428))) (.lf 23218415 23218415)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p8 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11729729 11729729) (.lf 12609701 15335589)) (.spT (.lf 11690414 11690414) (.lf 12585096 15298683))) (.lf 23150658 23150658)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p9 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11651476 11651476) (.lf 12548286 15255276)) (.spT (.lf 11612909 11612909) (.lf 12523777 15212386))) (.lf 23084384 23084384)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p10 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11574709 11574709) (.lf 12483185 15166486)) (.spT (.lf 11536870 11536870) (.lf 12452798 15130021))) (.lf 23019549 23019549)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p11 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11499387 11499387) (.lf 12422457 15093087)) (.spT (.lf 11462255 11462255) (.lf 12386134 15044656))) (.lf 22956112 22956112)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p12 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11425469 11425469) (.lf 12355784 15003805)) (.spT (.lf 11389024 11389024) (.lf 12325633 14967624))) (.lf 22894034 22894034)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p13 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11352916 11352916) (.lf 12293535 14926575)) (.spT (.lf 11317140 11317140) (.lf 12263565 14890611))) (.lf 22833276 22833276)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p14 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10134139 12272323) (.lf 12237451 14853661)) (.spT (.lf 10109469 12236902) (.lf 12207661 14811956))) (.lf 22773801 22773801)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_17_p15 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10084829 12204080) (.lf 12177907 14772857)) (.spT (.lf 10055312 12175956) (.lf 12142264 14737215))) (.lf 20446567 24836900)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_17 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12414862 12414862) (.lf 13197996 16098757)) (.spT (.lf 12368689 12368689) (.lf 13159292 16047152))) (.lf 23738219 23738219)) (.spT (.spC (.spT (.lf 12322997 12322997) (.lf 13114090 15991929)) (.spT (.lf 12277776 12277776) (.lf 13088675 15941099))) (.lf 23658725 23658725))) (.spC (.spT (.spC (.spT (.lf 12233019 12233019) (.lf 13037565 15889364)) (.spT (.lf 12188720 12188720) (.lf 12999220 15844627))) (.lf 23581067 23581067)) (.spT (.spC (.spT (.lf 12144872 12144872) (.lf 12955036 15783186)) (.spT (.lf 12101467 12101467) (.lf 12929832 15745380))) (.lf 23505190 23505190)))) (.spC (.spC (.spT (.spC (.spT (.lf 12058500 12058500) (.lf 12899092 15705276)) (.spT (.lf 12015962 12015962) (.lf 12855132 15655036))) (.lf 23431037 23431037)) (.spT (.spC (.spT (.lf 11973849 11973849) (.lf 12817508 15611110)) (.spT (.lf 11932154 11932154) (.lf 12786245 15561090))) (.lf 23358557 23358557))) (.spC (.spT (.spC (.spT (.lf 11890869 11890869) (.lf 12748812 15517433)) (.spT (.lf 11849991 11849991) (.lf 12711462 15467633))) (.lf 23287699 23287699)) (.spT (.spC (.spT (.lf 11809512 11809512) (.lf 12683061 15433827)) (.spT (.lf 11769426 11769426) (.lf 12646012 15384428))) (.lf 23218415 23218415))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11729729 11729729) (.lf 12609701 15335589)) (.spT (.lf 11690414 11690414) (.lf 12585096 15298683))) (.lf 23150658 23150658)) (.spT (.spC (.spT (.lf 11651476 11651476) (.lf 12548286 15255276)) (.spT (.lf 11612909 11612909) (.lf 12523777 15212386))) (.lf 23084384 23084384))) (.spC (.spT (.spC (.spT (.lf 11574709 11574709) (.lf 12483185 15166486)) (.spT (.lf 11536870 11536870) (.lf 12452798 15130021))) (.lf 23019549 23019549)) (.spT (.spC (.spT (.lf 11499387 11499387) (.lf 12422457 15093087)) (.spT (.lf 11462255 11462255) (.lf 12386134 15044656))) (.lf 22956112 22956112)))) (.spC (.spC (.spT (.spC (.spT (.lf 11425469 11425469) (.lf 12355784 15003805)) (.spT (.lf 11389024 11389024) (.lf 12325633 14967624))) (.lf 22894034 22894034)) (.spT (.spC (.spT (.lf 11352916 11352916) (.lf 12293535 14926575)) (.spT (.lf 11317140 11317140) (.lf 12263565 14890611))) (.lf 22833276 22833276))) (.spC (.spT (.spC (.spT (.lf 10134139 12272323) (.lf 12237451 14853661)) (.spT (.lf 10109469 12236902) (.lf 12207661 14811956))) (.lf 22773801 22773801)) (.spT (.spC (.spT (.lf 10084829 12204080) (.lf 12177907 14772857)) (.spT (.lf 10055312 12175956) (.lf 12142264 14737215))) (.lf 20446567 24836900)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩) (by decide +kernel) c4_B2b_sub_17_p0 c4_B2b_sub_17_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩) (by decide +kernel) c4_B2b_sub_17_p2 c4_B2b_sub_17_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩) (by decide +kernel) c4_B2b_sub_17_p4 c4_B2b_sub_17_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩) (by decide +kernel) c4_B2b_sub_17_p6 c4_B2b_sub_17_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩) (by decide +kernel) c4_B2b_sub_17_p8 c4_B2b_sub_17_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩) (by decide +kernel) c4_B2b_sub_17_p10 c4_B2b_sub_17_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩) (by decide +kernel) c4_B2b_sub_17_p12 c4_B2b_sub_17_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩) (by decide +kernel) c4_B2b_sub_17_p14 c4_B2b_sub_17_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14199723 14199723) (.lf 14729895 18070645)) (.spT (.lf 14133111 14133111) (.lf 14657971 17984337))) (.lf 18667589 22942916)) (.spT (.spC (.spT (.lf 14067329 14067329) (.lf 14599721 17910468)) (.spT (.lf 14002362 14002362) (.lf 14549916 17846434))) (.lf 18558422 22797359))) (.spC (.spT (.spC (.spT (.lf 13938194 13938194) (.lf 14493252 17772341)) (.spT (.lf 13874810 13874810) (.lf 14436610 17701538))) (.lf 18468085 22670845)) (.spT (.spC (.spT (.lf 13812197 13812197) (.lf 14385922 17634371)) (.spT (.lf 13750341 13750341) (.lf 14329891 17564332))) (.lf 18360190 22526985)))) (.spC (.spC (.spT (.spC (.spT (.lf 13689227 13689227) (.lf 14287869 17503801)) (.spT (.lf 13628843 13628843) (.lf 14232111 17434104))) (.lf 18270630 22402101)) (.spT (.spC (.spT (.lf 13569175 13569175) (.lf 14176680 17366312)) (.spT (.lf 13510210 13510210) (.lf 14121248 17297022))) (.lf 18163888 22277569))) (.spC (.spT (.spC (.spT (.lf 13451937 13451937) (.lf 14080265 17239046)) (.spT (.lf 13394343 13394343) (.lf 14025103 17170092))) (.lf 18075696 22154037)) (.spT (.spC (.spT (.lf 13337416 13337416) (.lf 13984268 17112324)) (.spT (.lf 13281146 13281146) (.lf 13929374 17043706))) (.lf 17987693 22030834))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13225519 13225519) (.lf 13885444 16986969)) (.spT (.lf 13170526 13170526) (.lf 13838169 16926187))) (.lf 17883042 21908517)) (.spT (.spC (.spT (.lf 13116156 13116156) (.lf 13790893 16862061)) (.spT (.lf 13062398 13062398) (.lf 13750569 16808296))) (.lf 17795892 21786508))) (.spC (.spT (.spC (.spT (.lf 13009242 13009242) (.lf 13697090 16750601)) (.spT (.lf 12956677 12956677) (.lf 13656923 16690350))) (.lf 17726681 21682673)) (.spT (.spC (.spT (.lf 12904695 12904695) (.lf 13617068 16631969)) (.spT (.lf 12853285 12853285) (.lf 13577136 16578725))) (.lf 17623117 21561849)))) (.spC (.spC (.spT (.spC (.spT (.lf 12802438 12802438) (.lf 13523966 16521288)) (.spT (.lf 12752144 12752144) (.lf 13484189 16468252))) (.lf 17554102 21458379)) (.spT (.spC (.spT (.lf 12702395 12702395) (.lf 13439732 16410782)) (.spT (.lf 12653183 12653183) (.lf 13394018 16352008))) (.lf 17468639 21355823))) (.spC (.spT (.spC (.spT (.lf 12604497 12604497) (.lf 13361289 16306711)) (.spT (.lf 12556330 12556330) (.lf 13315798 16248223))) (.lf 23902957 23902957)) (.spT (.spC (.spT (.lf 12508674 12508674) (.lf 13276825 16193514)) (.spT (.lf 12461520 12461520) (.lf 13231468 16141677))) (.lf 23819609 23819609)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12414862 12414862) (.lf 13197996 16098757)) (.spT (.lf 12368689 12368689) (.lf 13159292 16047152))) (.lf 23738219 23738219)) (.spT (.spC (.spT (.lf 12322997 12322997) (.lf 13114090 15991929)) (.spT (.lf 12277776 12277776) (.lf 13088675 15941099))) (.lf 23658725 23658725))) (.spC (.spT (.spC (.spT (.lf 12233019 12233019) (.lf 13037565 15889364)) (.spT (.lf 12188720 12188720) (.lf 12999220 15844627))) (.lf 23581067 23581067)) (.spT (.spC (.spT (.lf 12144872 12144872) (.lf 12955036 15783186)) (.spT (.lf 12101467 12101467) (.lf 12929832 15745380))) (.lf 23505190 23505190)))) (.spC (.spC (.spT (.spC (.spT (.lf 12058500 12058500) (.lf 12899092 15705276)) (.spT (.lf 12015962 12015962) (.lf 12855132 15655036))) (.lf 23431037 23431037)) (.spT (.spC (.spT (.lf 11973849 11973849) (.lf 12817508 15611110)) (.spT (.lf 11932154 11932154) (.lf 12786245 15561090))) (.lf 23358557 23358557))) (.spC (.spT (.spC (.spT (.lf 11890869 11890869) (.lf 12748812 15517433)) (.spT (.lf 11849991 11849991) (.lf 12711462 15467633))) (.lf 23287699 23287699)) (.spT (.spC (.spT (.lf 11809512 11809512) (.lf 12683061 15433827)) (.spT (.lf 11769426 11769426) (.lf 12646012 15384428))) (.lf 23218415 23218415))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11729729 11729729) (.lf 12609701 15335589)) (.spT (.lf 11690414 11690414) (.lf 12585096 15298683))) (.lf 23150658 23150658)) (.spT (.spC (.spT (.lf 11651476 11651476) (.lf 12548286 15255276)) (.spT (.lf 11612909 11612909) (.lf 12523777 15212386))) (.lf 23084384 23084384))) (.spC (.spT (.spC (.spT (.lf 11574709 11574709) (.lf 12483185 15166486)) (.spT (.lf 11536870 11536870) (.lf 12452798 15130021))) (.lf 23019549 23019549)) (.spT (.spC (.spT (.lf 11499387 11499387) (.lf 12422457 15093087)) (.spT (.lf 11462255 11462255) (.lf 12386134 15044656))) (.lf 22956112 22956112)))) (.spC (.spC (.spT (.spC (.spT (.lf 11425469 11425469) (.lf 12355784 15003805)) (.spT (.lf 11389024 11389024) (.lf 12325633 14967624))) (.lf 22894034 22894034)) (.spT (.spC (.spT (.lf 11352916 11352916) (.lf 12293535 14926575)) (.spT (.lf 11317140 11317140) (.lf 12263565 14890611))) (.lf 22833276 22833276))) (.spC (.spT (.spC (.spT (.lf 10134139 12272323) (.lf 12237451 14853661)) (.spT (.lf 10109469 12236902) (.lf 12207661 14811956))) (.lf 22773801 22773801)) (.spT (.spC (.spT (.lf 10084829 12204080) (.lf 12177907 14772857)) (.spT (.lf 10055312 12175956) (.lf 12142264 14737215))) (.lf 20446567 24836900)))))) = true) :=
  ⟨c4_B2b_sub_16, c4_B2b_sub_17⟩
