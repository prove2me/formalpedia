-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P09_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:23:11.971917+00:00
-- url     : https://prove2.me/submissions/c994fe31-65c3-4a90-950c-7cfb1d87a273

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_137_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12083028 12083028) (.lf 14597522 14597522)) (.spT (.lf 12074266 12074266) (.lf 14589177 14589177))) (.spC (.spT (.lf 17112015 17112015) (.lf 18236629 18487790)) (.spT (.lf 17104088 17104088) (.lf 18236629 18487790)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_137_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12065528 12065528) (.lf 14580859 14580859)) (.spT (.lf 12056815 12056815) (.lf 14572567 14572567))) (.spC (.spT (.lf 17096189 17096189) (.lf 18222875 18478912)) (.spT (.lf 17088318 17088318) (.lf 18222875 18470005)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_137_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23394803 23394803) (.lf 28424207 28424207)) (.spT (.lf 23381102 23381102) (.lf 28412183 28412183))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_137_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12048127 12048127) (.lf 14564301 14564301)) (.spT (.lf 12039463 12039463) (.lf 14556060 14556060))) (.spC (.spT (.lf 17080474 17080474) (.lf 18205084 18450162)) (.spT (.lf 17072658 17072658) (.lf 18205084 18450162)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_137_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12030824 12030824) (.lf 14547846 14547846)) (.spT (.lf 12022208 12022208) (.lf 14539657 14539657))) (.spC (.spT (.lf 17064868 17064868) (.lf 18196221 18449226)) (.spT (.lf 17057106 17057106) (.lf 18187331 18440337)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_137_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23367526 23367526) (.lf 28400296 28400296)) (.spT (.lf 23354073 23354073) (.lf 28388543 28388543))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_137_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12013617 12013617) (.lf 14531494 14531494)) (.spT (.lf 12005050 12005050) (.lf 14523357 14523357))) (.spC (.spT (.lf 17049371 17049371) (.lf 18178442 18431518)) (.spT (.lf 17041663 17041663) (.lf 18169562 18422638)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_137_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11996508 11996508) (.lf 14515245 14515245)) (.spT (.lf 11987989 11987989) (.lf 14507158 14507158))) (.spC (.spT (.lf 17033982 17033982) (.lf 18169579 18413741)) (.spT (.lf 17026327 17026327) (.lf 18160707 18404869)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_137_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23340742 23340742) (.lf 28376925 28376925)) (.spT (.lf 23327533 23327533) (.lf 28365439 28365439))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_137_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11979494 11979494) (.lf 14499096 14499096)) (.spT (.lf 11971022 11971022) (.lf 14491060 14491060))) (.spC (.spT (.lf 17018699 17018699) (.lf 18151835 18396082)) (.spT (.lf 17011098 17011098) (.lf 18142972 18387218)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_137_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11962575 11962575) (.lf 14483049 14483049)) (.spT (.lf 11954151 11954151) (.lf 14475063 14475063))) (.spC (.spT (.lf 17003523 17003523) (.lf 18134117 18378330)) (.spT (.lf 16995974 16995974) (.lf 18134117 18378330)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_137_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23314445 23314445) (.lf 28354086 28354086)) (.spT (.lf 23301477 23301477) (.lf 28342863 28342863))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_137 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12083028 12083028) (.lf 14597522 14597522)) (.spT (.lf 12074266 12074266) (.lf 14589177 14589177))) (.spC (.spT (.lf 17112015 17112015) (.lf 18236629 18487790)) (.spT (.lf 17104088 17104088) (.lf 18236629 18487790)))) (.spT (.spC (.spT (.lf 12065528 12065528) (.lf 14580859 14580859)) (.spT (.lf 12056815 12056815) (.lf 14572567 14572567))) (.spC (.spT (.lf 17096189 17096189) (.lf 18222875 18478912)) (.spT (.lf 17088318 17088318) (.lf 18222875 18470005))))) (.spC (.spT (.lf 23394803 23394803) (.lf 28424207 28424207)) (.spT (.lf 23381102 23381102) (.lf 28412183 28412183)))) (.spT (.spC (.spT (.spC (.spT (.lf 12048127 12048127) (.lf 14564301 14564301)) (.spT (.lf 12039463 12039463) (.lf 14556060 14556060))) (.spC (.spT (.lf 17080474 17080474) (.lf 18205084 18450162)) (.spT (.lf 17072658 17072658) (.lf 18205084 18450162)))) (.spT (.spC (.spT (.lf 12030824 12030824) (.lf 14547846 14547846)) (.spT (.lf 12022208 12022208) (.lf 14539657 14539657))) (.spC (.spT (.lf 17064868 17064868) (.lf 18196221 18449226)) (.spT (.lf 17057106 17057106) (.lf 18187331 18440337))))) (.spC (.spT (.lf 23367526 23367526) (.lf 28400296 28400296)) (.spT (.lf 23354073 23354073) (.lf 28388543 28388543))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12013617 12013617) (.lf 14531494 14531494)) (.spT (.lf 12005050 12005050) (.lf 14523357 14523357))) (.spC (.spT (.lf 17049371 17049371) (.lf 18178442 18431518)) (.spT (.lf 17041663 17041663) (.lf 18169562 18422638)))) (.spT (.spC (.spT (.lf 11996508 11996508) (.lf 14515245 14515245)) (.spT (.lf 11987989 11987989) (.lf 14507158 14507158))) (.spC (.spT (.lf 17033982 17033982) (.lf 18169579 18413741)) (.spT (.lf 17026327 17026327) (.lf 18160707 18404869))))) (.spC (.spT (.lf 23340742 23340742) (.lf 28376925 28376925)) (.spT (.lf 23327533 23327533) (.lf 28365439 28365439)))) (.spT (.spC (.spT (.spC (.spT (.lf 11979494 11979494) (.lf 14499096 14499096)) (.spT (.lf 11971022 11971022) (.lf 14491060 14491060))) (.spC (.spT (.lf 17018699 17018699) (.lf 18151835 18396082)) (.spT (.lf 17011098 17011098) (.lf 18142972 18387218)))) (.spT (.spC (.spT (.lf 11962575 11962575) (.lf 14483049 14483049)) (.spT (.lf 11954151 11954151) (.lf 14475063 14475063))) (.spC (.spT (.lf 17003523 17003523) (.lf 18134117 18378330)) (.spT (.lf 16995974 16995974) (.lf 18134117 18378330))))) (.spC (.spT (.lf 23314445 23314445) (.lf 28354086 28354086)) (.spT (.lf 23301477 23301477) (.lf 28342863 28342863)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩) (by decide +kernel) c4_B0b_sub_137_p0 c4_B0b_sub_137_p1) c4_B0b_sub_137_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩) (by decide +kernel) c4_B0b_sub_137_p3 c4_B0b_sub_137_p4) c4_B0b_sub_137_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩) (by decide +kernel) c4_B0b_sub_137_p6 c4_B0b_sub_137_p7) c4_B0b_sub_137_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩) (by decide +kernel) c4_B0b_sub_137_p9 c4_B0b_sub_137_p10) c4_B0b_sub_137_p11)))

private theorem c4_B0b_sub_138_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 38258502 38987047) (.lf 38258502 38987047)) (.lf 48542916 48542916)) (.spT (.spC (.lf 38183851 38912725) (.spT (.lf 36088408 36088408) (.lf 38165207 38931370))) (.lf 48459786 48459786))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_138_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩ ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.lf 38109392 38838563) (.spT (.lf 36010067 36010067) (.lf 38090784 38857171))) (.lf 48378626 48378626)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_138_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35971507 35971507) (.lf 38053595 38817779)) (.spT (.lf 35933347 35933347) (.lf 38016433 38780617))) (.lf 48299395 48299395)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_138_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35895585 35895585) (.lf 37979343 38743817)) (.spT (.lf 35858215 35858215) (.lf 37942254 38688183))) (.lf 48222050 48222050)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_138_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩ ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35821234 35821234) (.lf 37905246 38651366)) (.spT (.lf 35784637 35784637) (.lf 37868211 38614331))) (.lf 48146551 48146551)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_138_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩ ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35748420 35748420) (.lf 37831284 38577628)) (.spT (.lf 35712579 35712579) (.lf 37812803 38540665))) (.lf 48072861 48072861)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_138_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35677110 35677110) (.lf 37757440 38501596)) (.spT (.lf 35642010 35642010) (.lf 37738986 38483141))) (.lf 48000940 48000940)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_138_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35607273 35607273) (.lf 37702458 38428297)) (.spT (.lf 35572898 35572898) (.lf 37665604 38391442))) (.lf 47930752 47930752)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_138_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35538880 35538880) (.lf 37628884 38354912)) (.spT (.lf 35505215 35505215) (.lf 37610483 38336511))) (.lf 47862262 47862262)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_138_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35471899 35471899) (.lf 37573790 38297650)) (.spT (.lf 35438930 35438930) (.lf 37518670 38260903))) (.lf 47795435 47795435)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_138_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35406303 35406303) (.lf 37500457 38224479)) (.spT (.lf 35374015 35374015) (.lf 37463764 38206132))) (.lf 47730237 47730237)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_138_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35342063 35342063) (.lf 37445551 38169795)) (.spT (.lf 35310444 35310444) (.lf 37408912 38114836))) (.lf 47666636 47666636)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_138_p12 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35279153 35279153) (.lf 37390753 38096865)) (.spT (.lf 35248188 35248188) (.lf 37354167 38060280))) (.lf 47604600 47604600)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_138_p13 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35217545 35217545) (.lf 37336044 38042344)) (.spT (.lf 35187222 35187222) (.lf 37299511 38005812))) (.lf 47544097 47544097)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_138_p14 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35157215 35157215) (.lf 37272058 37976076)) (.spT (.lf 35127521 35127521) (.lf 37235660 37939677))) (.lf 47485099 47485099)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_138 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 38258502 38987047) (.lf 38258502 38987047)) (.lf 48542916 48542916)) (.spT (.spC (.lf 38183851 38912725) (.spT (.lf 36088408 36088408) (.lf 38165207 38931370))) (.lf 48459786 48459786))) (.spC (.spT (.spC (.lf 38109392 38838563) (.spT (.lf 36010067 36010067) (.lf 38090784 38857171))) (.lf 48378626 48378626)) (.spT (.spC (.spT (.lf 35971507 35971507) (.lf 38053595 38817779)) (.spT (.lf 35933347 35933347) (.lf 38016433 38780617))) (.lf 48299395 48299395)))) (.spC (.spC (.spT (.spC (.spT (.lf 35895585 35895585) (.lf 37979343 38743817)) (.spT (.lf 35858215 35858215) (.lf 37942254 38688183))) (.lf 48222050 48222050)) (.spT (.spC (.spT (.lf 35821234 35821234) (.lf 37905246 38651366)) (.spT (.lf 35784637 35784637) (.lf 37868211 38614331))) (.lf 48146551 48146551))) (.spC (.spT (.spC (.spT (.lf 35748420 35748420) (.lf 37831284 38577628)) (.spT (.lf 35712579 35712579) (.lf 37812803 38540665))) (.lf 48072861 48072861)) (.spT (.spC (.spT (.lf 35677110 35677110) (.lf 37757440 38501596)) (.spT (.lf 35642010 35642010) (.lf 37738986 38483141))) (.lf 48000940 48000940))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35607273 35607273) (.lf 37702458 38428297)) (.spT (.lf 35572898 35572898) (.lf 37665604 38391442))) (.lf 47930752 47930752)) (.spT (.spC (.spT (.lf 35538880 35538880) (.lf 37628884 38354912)) (.spT (.lf 35505215 35505215) (.lf 37610483 38336511))) (.lf 47862262 47862262))) (.spC (.spT (.spC (.spT (.lf 35471899 35471899) (.lf 37573790 38297650)) (.spT (.lf 35438930 35438930) (.lf 37518670 38260903))) (.lf 47795435 47795435)) (.spT (.spC (.spT (.lf 35406303 35406303) (.lf 37500457 38224479)) (.spT (.lf 35374015 35374015) (.lf 37463764 38206132))) (.lf 47730237 47730237)))) (.spC (.spC (.spT (.spC (.spT (.lf 35342063 35342063) (.lf 37445551 38169795)) (.spT (.lf 35310444 35310444) (.lf 37408912 38114836))) (.lf 47666636 47666636)) (.spT (.spC (.spT (.lf 35279153 35279153) (.lf 37390753 38096865)) (.spT (.lf 35248188 35248188) (.lf 37354167 38060280))) (.lf 47604600 47604600))) (.spC (.spT (.spC (.spT (.lf 35217545 35217545) (.lf 37336044 38042344)) (.spT (.lf 35187222 35187222) (.lf 37299511 38005812))) (.lf 47544097 47544097)) (.spT (.spC (.spT (.lf 35157215 35157215) (.lf 37272058 37976076)) (.spT (.lf 35127521 35127521) (.lf 37235660 37939677))) (.lf 47485099 47485099)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217724678921549159197589897216, 0, true⟩) (by decide +kernel) c4_B0b_sub_138_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217802050174004495464771092480, 0, true⟩) (by decide +kernel) c4_B0b_sub_138_p1 c4_B0b_sub_138_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218034163931370504266314678272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217956792678915167999133483008, 0, true⟩) (by decide +kernel) c4_B0b_sub_138_p3 c4_B0b_sub_138_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218111535183825840533495873536, 0, true⟩) (by decide +kernel) c4_B0b_sub_138_p5 c4_B0b_sub_138_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) c4_B0b_sub_138_p7 c4_B0b_sub_138_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) c4_B0b_sub_138_p9 c4_B0b_sub_138_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) c4_B0b_sub_138_p11 c4_B0b_sub_138_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) c4_B0b_sub_138_p13 c4_B0b_sub_138_p14))))

private theorem c4_B0b_sub_139_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35098137 35098137) (.lf 37200185 37905499)) (.spT (.lf 35069060 35069060) (.lf 37182012 37887326))) (.lf 47427575 47427575)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 35040287 35040287) (.lf 37154295 37851100)) (.spT (.lf 35011815 35011815) (.lf 37118065 37814870))) (.lf 47371498 47371498)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34983642 34983642) (.lf 37099914 37796852)) (.spT (.lf 34955763 34955763) (.lf 37063737 37760675))) (.lf 47316840 47316840)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34928177 34928177) (.lf 37045613 37740247)) (.spT (.lf 34900881 34900881) (.lf 37027542 37704105))) (.lf 47263573 47263573)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34873872 34873872) (.lf 36991311 37686092)) (.spT (.lf 34847148 34847148) (.lf 36973267 37650003))) (.lf 47211673 47211673)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34820704 34820704) (.lf 36937178 37614029)) (.spT (.lf 34794540 34794540) (.lf 36919151 37596002))) (.lf 47161113 47161113)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34768653 34768653) (.lf 36901115 37578139)) (.spT (.lf 34743039 34743039) (.lf 36865114 37542137))) (.lf 47111868 47111868)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34717696 34717696) (.lf 36847096 37524234)) (.spT (.lf 34692622 34692622) (.lf 36829113 37488268))) (.lf 47063915 47063915)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34667815 34667815) (.lf 36793600 37468090)) (.spT (.lf 34643271 34643271) (.lf 36793600 37450124))) (.lf 47017230 47017230)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34618989 34618989) (.lf 36757704 37414342)) (.spT (.lf 34594966 34594966) (.lf 36721808 37396394))) (.lf 46971790 46971790)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34571200 34571200) (.lf 36703895 37360744)) (.spT (.lf 34547689 34547689) (.lf 36685973 37342822))) (.lf 46927573 46927573)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34524429 34524429) (.lf 36663276 37320279)) (.spT (.lf 34501420 34501420) (.lf 36645391 37302394))) (.lf 46884557 46884557)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p12 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34478658 34478658) (.lf 36627489 37279798)) (.spT (.lf 34456142 34456142) (.lf 36591755 37244064))) (.lf 46842721 46842721)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p13 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34433870 34433870) (.lf 36573888 37226316)) (.spT (.lf 34411838 34411838) (.lf 36556038 37208466))) (.lf 46802044 46802044)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p14 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34390046 34390046) (.lf 36551163 37188296)) (.spT (.lf 34368491 34368491) (.lf 36515538 37152671))) (.lf 46762507 46762507)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_139_p15 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 34347170 34347170) (.lf 36497691 37134938)) (.spT (.lf 34326083 34326083) (.lf 36479896 37117143))) (.lf 46724089 46724089)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_139 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35098137 35098137) (.lf 37200185 37905499)) (.spT (.lf 35069060 35069060) (.lf 37182012 37887326))) (.lf 47427575 47427575)) (.spT (.spC (.spT (.lf 35040287 35040287) (.lf 37154295 37851100)) (.spT (.lf 35011815 35011815) (.lf 37118065 37814870))) (.lf 47371498 47371498))) (.spC (.spT (.spC (.spT (.lf 34983642 34983642) (.lf 37099914 37796852)) (.spT (.lf 34955763 34955763) (.lf 37063737 37760675))) (.lf 47316840 47316840)) (.spT (.spC (.spT (.lf 34928177 34928177) (.lf 37045613 37740247)) (.spT (.lf 34900881 34900881) (.lf 37027542 37704105))) (.lf 47263573 47263573)))) (.spC (.spC (.spT (.spC (.spT (.lf 34873872 34873872) (.lf 36991311 37686092)) (.spT (.lf 34847148 34847148) (.lf 36973267 37650003))) (.lf 47211673 47211673)) (.spT (.spC (.spT (.lf 34820704 34820704) (.lf 36937178 37614029)) (.spT (.lf 34794540 34794540) (.lf 36919151 37596002))) (.lf 47161113 47161113))) (.spC (.spT (.spC (.spT (.lf 34768653 34768653) (.lf 36901115 37578139)) (.spT (.lf 34743039 34743039) (.lf 36865114 37542137))) (.lf 47111868 47111868)) (.spT (.spC (.spT (.lf 34717696 34717696) (.lf 36847096 37524234)) (.spT (.lf 34692622 34692622) (.lf 36829113 37488268))) (.lf 47063915 47063915))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34667815 34667815) (.lf 36793600 37468090)) (.spT (.lf 34643271 34643271) (.lf 36793600 37450124))) (.lf 47017230 47017230)) (.spT (.spC (.spT (.lf 34618989 34618989) (.lf 36757704 37414342)) (.spT (.lf 34594966 34594966) (.lf 36721808 37396394))) (.lf 46971790 46971790))) (.spC (.spT (.spC (.spT (.lf 34571200 34571200) (.lf 36703895 37360744)) (.spT (.lf 34547689 34547689) (.lf 36685973 37342822))) (.lf 46927573 46927573)) (.spT (.spC (.spT (.lf 34524429 34524429) (.lf 36663276 37320279)) (.spT (.lf 34501420 34501420) (.lf 36645391 37302394))) (.lf 46884557 46884557)))) (.spC (.spC (.spT (.spC (.spT (.lf 34478658 34478658) (.lf 36627489 37279798)) (.spT (.lf 34456142 34456142) (.lf 36591755 37244064))) (.lf 46842721 46842721)) (.spT (.spC (.spT (.lf 34433870 34433870) (.lf 36573888 37226316)) (.spT (.lf 34411838 34411838) (.lf 36556038 37208466))) (.lf 46802044 46802044))) (.spC (.spT (.spC (.spT (.lf 34390046 34390046) (.lf 36551163 37188296)) (.spT (.lf 34368491 34368491) (.lf 36515538 37152671))) (.lf 46762507 46762507)) (.spT (.spC (.spT (.lf 34347170 34347170) (.lf 36497691 37134938)) (.spT (.lf 34326083 34326083) (.lf 36479896 37117143))) (.lf 46724089 46724089)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B0b_sub_139_p0 c4_B0b_sub_139_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B0b_sub_139_p2 c4_B0b_sub_139_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B0b_sub_139_p4 c4_B0b_sub_139_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B0b_sub_139_p6 c4_B0b_sub_139_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B0b_sub_139_p8 c4_B0b_sub_139_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B0b_sub_139_p10 c4_B0b_sub_139_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B0b_sub_139_p12 c4_B0b_sub_139_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B0b_sub_139_p14 c4_B0b_sub_139_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12083028 12083028) (.lf 14597522 14597522)) (.spT (.lf 12074266 12074266) (.lf 14589177 14589177))) (.spC (.spT (.lf 17112015 17112015) (.lf 18236629 18487790)) (.spT (.lf 17104088 17104088) (.lf 18236629 18487790)))) (.spT (.spC (.spT (.lf 12065528 12065528) (.lf 14580859 14580859)) (.spT (.lf 12056815 12056815) (.lf 14572567 14572567))) (.spC (.spT (.lf 17096189 17096189) (.lf 18222875 18478912)) (.spT (.lf 17088318 17088318) (.lf 18222875 18470005))))) (.spC (.spT (.lf 23394803 23394803) (.lf 28424207 28424207)) (.spT (.lf 23381102 23381102) (.lf 28412183 28412183)))) (.spT (.spC (.spT (.spC (.spT (.lf 12048127 12048127) (.lf 14564301 14564301)) (.spT (.lf 12039463 12039463) (.lf 14556060 14556060))) (.spC (.spT (.lf 17080474 17080474) (.lf 18205084 18450162)) (.spT (.lf 17072658 17072658) (.lf 18205084 18450162)))) (.spT (.spC (.spT (.lf 12030824 12030824) (.lf 14547846 14547846)) (.spT (.lf 12022208 12022208) (.lf 14539657 14539657))) (.spC (.spT (.lf 17064868 17064868) (.lf 18196221 18449226)) (.spT (.lf 17057106 17057106) (.lf 18187331 18440337))))) (.spC (.spT (.lf 23367526 23367526) (.lf 28400296 28400296)) (.spT (.lf 23354073 23354073) (.lf 28388543 28388543))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12013617 12013617) (.lf 14531494 14531494)) (.spT (.lf 12005050 12005050) (.lf 14523357 14523357))) (.spC (.spT (.lf 17049371 17049371) (.lf 18178442 18431518)) (.spT (.lf 17041663 17041663) (.lf 18169562 18422638)))) (.spT (.spC (.spT (.lf 11996508 11996508) (.lf 14515245 14515245)) (.spT (.lf 11987989 11987989) (.lf 14507158 14507158))) (.spC (.spT (.lf 17033982 17033982) (.lf 18169579 18413741)) (.spT (.lf 17026327 17026327) (.lf 18160707 18404869))))) (.spC (.spT (.lf 23340742 23340742) (.lf 28376925 28376925)) (.spT (.lf 23327533 23327533) (.lf 28365439 28365439)))) (.spT (.spC (.spT (.spC (.spT (.lf 11979494 11979494) (.lf 14499096 14499096)) (.spT (.lf 11971022 11971022) (.lf 14491060 14491060))) (.spC (.spT (.lf 17018699 17018699) (.lf 18151835 18396082)) (.spT (.lf 17011098 17011098) (.lf 18142972 18387218)))) (.spT (.spC (.spT (.lf 11962575 11962575) (.lf 14483049 14483049)) (.spT (.lf 11954151 11954151) (.lf 14475063 14475063))) (.spC (.spT (.lf 17003523 17003523) (.lf 18134117 18378330)) (.spT (.lf 16995974 16995974) (.lf 18134117 18378330))))) (.spC (.spT (.lf 23314445 23314445) (.lf 28354086 28354086)) (.spT (.lf 23301477 23301477) (.lf 28342863 28342863)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 38258502 38987047) (.lf 38258502 38987047)) (.lf 48542916 48542916)) (.spT (.spC (.lf 38183851 38912725) (.spT (.lf 36088408 36088408) (.lf 38165207 38931370))) (.lf 48459786 48459786))) (.spC (.spT (.spC (.lf 38109392 38838563) (.spT (.lf 36010067 36010067) (.lf 38090784 38857171))) (.lf 48378626 48378626)) (.spT (.spC (.spT (.lf 35971507 35971507) (.lf 38053595 38817779)) (.spT (.lf 35933347 35933347) (.lf 38016433 38780617))) (.lf 48299395 48299395)))) (.spC (.spC (.spT (.spC (.spT (.lf 35895585 35895585) (.lf 37979343 38743817)) (.spT (.lf 35858215 35858215) (.lf 37942254 38688183))) (.lf 48222050 48222050)) (.spT (.spC (.spT (.lf 35821234 35821234) (.lf 37905246 38651366)) (.spT (.lf 35784637 35784637) (.lf 37868211 38614331))) (.lf 48146551 48146551))) (.spC (.spT (.spC (.spT (.lf 35748420 35748420) (.lf 37831284 38577628)) (.spT (.lf 35712579 35712579) (.lf 37812803 38540665))) (.lf 48072861 48072861)) (.spT (.spC (.spT (.lf 35677110 35677110) (.lf 37757440 38501596)) (.spT (.lf 35642010 35642010) (.lf 37738986 38483141))) (.lf 48000940 48000940))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35607273 35607273) (.lf 37702458 38428297)) (.spT (.lf 35572898 35572898) (.lf 37665604 38391442))) (.lf 47930752 47930752)) (.spT (.spC (.spT (.lf 35538880 35538880) (.lf 37628884 38354912)) (.spT (.lf 35505215 35505215) (.lf 37610483 38336511))) (.lf 47862262 47862262))) (.spC (.spT (.spC (.spT (.lf 35471899 35471899) (.lf 37573790 38297650)) (.spT (.lf 35438930 35438930) (.lf 37518670 38260903))) (.lf 47795435 47795435)) (.spT (.spC (.spT (.lf 35406303 35406303) (.lf 37500457 38224479)) (.spT (.lf 35374015 35374015) (.lf 37463764 38206132))) (.lf 47730237 47730237)))) (.spC (.spC (.spT (.spC (.spT (.lf 35342063 35342063) (.lf 37445551 38169795)) (.spT (.lf 35310444 35310444) (.lf 37408912 38114836))) (.lf 47666636 47666636)) (.spT (.spC (.spT (.lf 35279153 35279153) (.lf 37390753 38096865)) (.spT (.lf 35248188 35248188) (.lf 37354167 38060280))) (.lf 47604600 47604600))) (.spC (.spT (.spC (.spT (.lf 35217545 35217545) (.lf 37336044 38042344)) (.spT (.lf 35187222 35187222) (.lf 37299511 38005812))) (.lf 47544097 47544097)) (.spT (.spC (.spT (.lf 35157215 35157215) (.lf 37272058 37976076)) (.spT (.lf 35127521 35127521) (.lf 37235660 37939677))) (.lf 47485099 47485099)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 35098137 35098137) (.lf 37200185 37905499)) (.spT (.lf 35069060 35069060) (.lf 37182012 37887326))) (.lf 47427575 47427575)) (.spT (.spC (.spT (.lf 35040287 35040287) (.lf 37154295 37851100)) (.spT (.lf 35011815 35011815) (.lf 37118065 37814870))) (.lf 47371498 47371498))) (.spC (.spT (.spC (.spT (.lf 34983642 34983642) (.lf 37099914 37796852)) (.spT (.lf 34955763 34955763) (.lf 37063737 37760675))) (.lf 47316840 47316840)) (.spT (.spC (.spT (.lf 34928177 34928177) (.lf 37045613 37740247)) (.spT (.lf 34900881 34900881) (.lf 37027542 37704105))) (.lf 47263573 47263573)))) (.spC (.spC (.spT (.spC (.spT (.lf 34873872 34873872) (.lf 36991311 37686092)) (.spT (.lf 34847148 34847148) (.lf 36973267 37650003))) (.lf 47211673 47211673)) (.spT (.spC (.spT (.lf 34820704 34820704) (.lf 36937178 37614029)) (.spT (.lf 34794540 34794540) (.lf 36919151 37596002))) (.lf 47161113 47161113))) (.spC (.spT (.spC (.spT (.lf 34768653 34768653) (.lf 36901115 37578139)) (.spT (.lf 34743039 34743039) (.lf 36865114 37542137))) (.lf 47111868 47111868)) (.spT (.spC (.spT (.lf 34717696 34717696) (.lf 36847096 37524234)) (.spT (.lf 34692622 34692622) (.lf 36829113 37488268))) (.lf 47063915 47063915))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 34667815 34667815) (.lf 36793600 37468090)) (.spT (.lf 34643271 34643271) (.lf 36793600 37450124))) (.lf 47017230 47017230)) (.spT (.spC (.spT (.lf 34618989 34618989) (.lf 36757704 37414342)) (.spT (.lf 34594966 34594966) (.lf 36721808 37396394))) (.lf 46971790 46971790))) (.spC (.spT (.spC (.spT (.lf 34571200 34571200) (.lf 36703895 37360744)) (.spT (.lf 34547689 34547689) (.lf 36685973 37342822))) (.lf 46927573 46927573)) (.spT (.spC (.spT (.lf 34524429 34524429) (.lf 36663276 37320279)) (.spT (.lf 34501420 34501420) (.lf 36645391 37302394))) (.lf 46884557 46884557)))) (.spC (.spC (.spT (.spC (.spT (.lf 34478658 34478658) (.lf 36627489 37279798)) (.spT (.lf 34456142 34456142) (.lf 36591755 37244064))) (.lf 46842721 46842721)) (.spT (.spC (.spT (.lf 34433870 34433870) (.lf 36573888 37226316)) (.spT (.lf 34411838 34411838) (.lf 36556038 37208466))) (.lf 46802044 46802044))) (.spC (.spT (.spC (.spT (.lf 34390046 34390046) (.lf 36551163 37188296)) (.spT (.lf 34368491 34368491) (.lf 36515538 37152671))) (.lf 46762507 46762507)) (.spT (.spC (.spT (.lf 34347170 34347170) (.lf 36497691 37134938)) (.spT (.lf 34326083 34326083) (.lf 36479896 37117143))) (.lf 46724089 46724089)))))) = true) :=
  ⟨c4_B0b_sub_137, c4_B0b_sub_138, c4_B0b_sub_139⟩
