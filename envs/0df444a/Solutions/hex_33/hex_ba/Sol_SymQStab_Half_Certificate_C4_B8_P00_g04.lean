-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P00_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:31:30.899837+00:00
-- url     : https://prove2.me/submissions/6294229b-812e-4c3b-a43b-380c71ce67dd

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_25_p0 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9929803 17537345) (.lf 11823394 20908859)) (.spT (.lf 9905513 17476179) (.lf 11794471 20839446))) (.lf 15632536 27640754)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p1 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9837482 17377391) (.lf 11768203 20779137)) (.spT (.lf 9813512 17322595) (.lf 11739528 20716052))) (.lf 15579209 27511244)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p2 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9789588 17265171) (.lf 11710909 20650355)) (.spT (.lf 9765699 17210562) (.lf 11682332 20587486))) (.lf 15526060 27397283)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p3 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9746644 17155794) (.lf 11659537 20526129)) (.spT (.lf 9722825 17107043) (.lf 11631043 20469142))) (.lf 15480617 27276104)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p4 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9692995 17054834) (.lf 11595358 20406617)) (.spT (.lf 9674045 17004713) (.lf 11572689 20349944))) (.lf 15435395 27155746)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p5 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9648945 16954260) (.lf 11542663 20290811)) (.spT (.lf 9630100 16814415) (.lf 11520119 20234451))) (.lf 15390218 27050333)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p6 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9566478 16764163) (.lf 11497739 20177554)) (.spT (.lf 9543100 16716308) (.lf 11469641 20121358))) (.lf 15345305 26945448)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p7 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9516626 16665036) (.lf 11437822 20060639)) (.spT (.lf 9502713 16614260) (.lf 11421101 20004899))) (.lf 15300392 26840651)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p8 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9479743 16568281) (.lf 11393494 19950724)) (.spT (.lf 9416827 16474884) (.lf 11371263 19895146))) (.lf 15255963 26722164)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p9 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9394942 16429096) (.lf 11344835 19841410)) (.spT (.lf 9376663 16380556) (.lf 11322763 19786231))) (.lf 15226195 26632861)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p10 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9358323 16338678) (.lf 11300616 19737692)) (.spT (.lf 9340098 16290280) (.lf 11278609 19682674))) (.lf 15181616 26528833)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p11 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9282415 16204614) (.lf 11262077 19636028)) (.spT (.lf 9255274 16159764) (.lf 11229147 19581145))) (.lf 15144588 26432560)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p12 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9232758 16116300) (.lf 11201830 19529358)) (.spT (.lf 9214708 16073698) (.lf 11179930 19480083))) (.lf 15107746 26336730)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p13 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9201236 16026904) (.lf 11163585 19428309)) (.spT (.lf 9183230 15984406) (.lf 11141739 19379154))) (.lf 15070898 26240925)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p14 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9160865 15897750) (.lf 11114603 19327647)) (.spT (.lf 9099571 15866337) (.lf 11092810 19289509))) (.lf 15034193 26145464)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_25_p15 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9083258 15816886) (.lf 11072924 19233921)) (.spT (.lf 9065620 15775144) (.lf 11051423 19185544))) (.lf 14990190 26057459)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_25 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9929803 17537345) (.lf 11823394 20908859)) (.spT (.lf 9905513 17476179) (.lf 11794471 20839446))) (.lf 15632536 27640754)) (.spT (.spC (.spT (.lf 9837482 17377391) (.lf 11768203 20779137)) (.spT (.lf 9813512 17322595) (.lf 11739528 20716052))) (.lf 15579209 27511244))) (.spC (.spT (.spC (.spT (.lf 9789588 17265171) (.lf 11710909 20650355)) (.spT (.lf 9765699 17210562) (.lf 11682332 20587486))) (.lf 15526060 27397283)) (.spT (.spC (.spT (.lf 9746644 17155794) (.lf 11659537 20526129)) (.spT (.lf 9722825 17107043) (.lf 11631043 20469142))) (.lf 15480617 27276104)))) (.spC (.spC (.spT (.spC (.spT (.lf 9692995 17054834) (.lf 11595358 20406617)) (.spT (.lf 9674045 17004713) (.lf 11572689 20349944))) (.lf 15435395 27155746)) (.spT (.spC (.spT (.lf 9648945 16954260) (.lf 11542663 20290811)) (.spT (.lf 9630100 16814415) (.lf 11520119 20234451))) (.lf 15390218 27050333))) (.spC (.spT (.spC (.spT (.lf 9566478 16764163) (.lf 11497739 20177554)) (.spT (.lf 9543100 16716308) (.lf 11469641 20121358))) (.lf 15345305 26945448)) (.spT (.spC (.spT (.lf 9516626 16665036) (.lf 11437822 20060639)) (.spT (.lf 9502713 16614260) (.lf 11421101 20004899))) (.lf 15300392 26840651))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9479743 16568281) (.lf 11393494 19950724)) (.spT (.lf 9416827 16474884) (.lf 11371263 19895146))) (.lf 15255963 26722164)) (.spT (.spC (.spT (.lf 9394942 16429096) (.lf 11344835 19841410)) (.spT (.lf 9376663 16380556) (.lf 11322763 19786231))) (.lf 15226195 26632861))) (.spC (.spT (.spC (.spT (.lf 9358323 16338678) (.lf 11300616 19737692)) (.spT (.lf 9340098 16290280) (.lf 11278609 19682674))) (.lf 15181616 26528833)) (.spT (.spC (.spT (.lf 9282415 16204614) (.lf 11262077 19636028)) (.spT (.lf 9255274 16159764) (.lf 11229147 19581145))) (.lf 15144588 26432560)))) (.spC (.spC (.spT (.spC (.spT (.lf 9232758 16116300) (.lf 11201830 19529358)) (.spT (.lf 9214708 16073698) (.lf 11179930 19480083))) (.lf 15107746 26336730)) (.spT (.spC (.spT (.lf 9201236 16026904) (.lf 11163585 19428309)) (.spT (.lf 9183230 15984406) (.lf 11141739 19379154))) (.lf 15070898 26240925))) (.spC (.spT (.spC (.spT (.lf 9160865 15897750) (.lf 11114603 19327647)) (.spT (.lf 9099571 15866337) (.lf 11092810 19289509))) (.lf 15034193 26145464)) (.spT (.spC (.spT (.lf 9083258 15816886) (.lf 11072924 19233921)) (.spT (.lf 9065620 15775144) (.lf 11051423 19185544))) (.lf 14990190 26057459)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) c4_B8_sub_25_p0 c4_B8_sub_25_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) c4_B8_sub_25_p2 c4_B8_sub_25_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) c4_B8_sub_25_p4 c4_B8_sub_25_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) c4_B8_sub_25_p6 c4_B8_sub_25_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) c4_B8_sub_25_p8 c4_B8_sub_25_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) c4_B8_sub_25_p10 c4_B8_sub_25_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) c4_B8_sub_25_p12 c4_B8_sub_25_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) c4_B8_sub_25_p14 c4_B8_sub_25_p15))))

private theorem c4_B8_sub_26_p0 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9048765 15692053) (.lf 11030875 19139201)) (.spT (.lf 9031160 15666610) (.lf 11009414 19085549))) (.lf 14962320 25972655)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p1 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9013538 15609803) (.lf 10987933 19043532)) (.spT (.lf 8995968 15573658) (.lf 10966514 19000694))) (.lf 14933125 25885070)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p2 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8978389 15536683) (.lf 10945084 18957022)) (.spT (.lf 8939535 15468631) (.lf 10923728 18903631))) (.lf 14889404 25797614)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p3 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8909499 15408933) (.lf 10913071 18861897)) (.spT (.lf 8892098 15383706) (.lf 10891756 18829925))) (.lf 14860351 25710457)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p4 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8874831 15338352) (.lf 10870607 18777879)) (.spT (.lf 8857464 15302536) (.lf 10849333 18735333))) (.lf 14831496 25623777)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p5 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8840181 15260942) (.lf 10828164 18687041)) (.spT (.lf 8822847 15193598) (.lf 10806932 18655193))) (.lf 14802557 25551428)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p6 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8814341 15151698) (.lf 10796513 18609956)) (.spT (.lf 8776012 15126600) (.lf 10775343 18557032))) (.lf 14759288 25464864)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p7 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8775555 15076612) (.lf 10749005 18519653)) (.spT (.lf 8720685 15039413) (.lf 10733151 18477376))) (.lf 14737689 25385667)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p8 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8703633 15004415) (.lf 10712163 18435655)) (.spT (.lf 8686500 14927233) (.lf 10691076 18393481))) (.lf 14701632 25305958)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p9 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8678100 14893403) (.lf 10680739 18356299)) (.spT (.lf 8669550 14854724) (.lf 10670216 18314208))) (.lf 14672946 25234243)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p10 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8652634 14824434) (.lf 10649396 18277167)) (.spT (.lf 8635568 14789234) (.lf 10628391 18235158))) (.lf 14644316 25162695)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p11 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8619706 14762698) (.lf 10608869 18202292)) (.spT (.lf 8561478 14686547) (.lf 10588108 18160770))) (.lf 14630029 25091259)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p12 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8548822 14647038) (.lf 10572457 18116125)) (.spT (.lf 8540449 14619371) (.lf 10562102 18085060))) (.lf 14594094 25019348)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p13 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8527226 14583899) (.lf 10545748 18044223)) (.spT (.lf 8510684 14549697) (.lf 10525291 18003308))) (.lf 14572727 24948123)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p14 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8502365 14523182) (.lf 10515002 17973417)) (.spT (.lf 8485856 14489047) (.lf 10494585 17932582))) (.lf 14544347 24884290)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_26_p15 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8432503 14458796) (.lf 10479227 17897292)) (.spT (.lf 8416097 14429807) (.lf 10458839 17861614))) (.lf 14523063 24813342)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_26 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9048765 15692053) (.lf 11030875 19139201)) (.spT (.lf 9031160 15666610) (.lf 11009414 19085549))) (.lf 14962320 25972655)) (.spT (.spC (.spT (.lf 9013538 15609803) (.lf 10987933 19043532)) (.spT (.lf 8995968 15573658) (.lf 10966514 19000694))) (.lf 14933125 25885070))) (.spC (.spT (.spC (.spT (.lf 8978389 15536683) (.lf 10945084 18957022)) (.spT (.lf 8939535 15468631) (.lf 10923728 18903631))) (.lf 14889404 25797614)) (.spT (.spC (.spT (.lf 8909499 15408933) (.lf 10913071 18861897)) (.spT (.lf 8892098 15383706) (.lf 10891756 18829925))) (.lf 14860351 25710457)))) (.spC (.spC (.spT (.spC (.spT (.lf 8874831 15338352) (.lf 10870607 18777879)) (.spT (.lf 8857464 15302536) (.lf 10849333 18735333))) (.lf 14831496 25623777)) (.spT (.spC (.spT (.lf 8840181 15260942) (.lf 10828164 18687041)) (.spT (.lf 8822847 15193598) (.lf 10806932 18655193))) (.lf 14802557 25551428))) (.spC (.spT (.spC (.spT (.lf 8814341 15151698) (.lf 10796513 18609956)) (.spT (.lf 8776012 15126600) (.lf 10775343 18557032))) (.lf 14759288 25464864)) (.spT (.spC (.spT (.lf 8775555 15076612) (.lf 10749005 18519653)) (.spT (.lf 8720685 15039413) (.lf 10733151 18477376))) (.lf 14737689 25385667))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8703633 15004415) (.lf 10712163 18435655)) (.spT (.lf 8686500 14927233) (.lf 10691076 18393481))) (.lf 14701632 25305958)) (.spT (.spC (.spT (.lf 8678100 14893403) (.lf 10680739 18356299)) (.spT (.lf 8669550 14854724) (.lf 10670216 18314208))) (.lf 14672946 25234243))) (.spC (.spT (.spC (.spT (.lf 8652634 14824434) (.lf 10649396 18277167)) (.spT (.lf 8635568 14789234) (.lf 10628391 18235158))) (.lf 14644316 25162695)) (.spT (.spC (.spT (.lf 8619706 14762698) (.lf 10608869 18202292)) (.spT (.lf 8561478 14686547) (.lf 10588108 18160770))) (.lf 14630029 25091259)))) (.spC (.spC (.spT (.spC (.spT (.lf 8548822 14647038) (.lf 10572457 18116125)) (.spT (.lf 8540449 14619371) (.lf 10562102 18085060))) (.lf 14594094 25019348)) (.spT (.spC (.spT (.lf 8527226 14583899) (.lf 10545748 18044223)) (.spT (.lf 8510684 14549697) (.lf 10525291 18003308))) (.lf 14572727 24948123))) (.spC (.spT (.spC (.spT (.lf 8502365 14523182) (.lf 10515002 17973417)) (.spT (.lf 8485856 14489047) (.lf 10494585 17932582))) (.lf 14544347 24884290)) (.spT (.spC (.spT (.lf 8432503 14458796) (.lf 10479227 17897292)) (.spT (.lf 8416097 14429807) (.lf 10458839 17861614))) (.lf 14523063 24813342)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) c4_B8_sub_26_p0 c4_B8_sub_26_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) c4_B8_sub_26_p2 c4_B8_sub_26_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) c4_B8_sub_26_p4 c4_B8_sub_26_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) c4_B8_sub_26_p6 c4_B8_sub_26_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) c4_B8_sub_26_p8 c4_B8_sub_26_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) c4_B8_sub_26_p10 c4_B8_sub_26_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) c4_B8_sub_26_p12 c4_B8_sub_26_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) c4_B8_sub_26_p14 c4_B8_sub_26_p15))))

private theorem c4_B8_sub_27_p0 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 32145213 59551098) (.lf 32145213 59551098)) (.spC (.lf 31895055 58675547) (.lf 31895055 58675547))) (.spC (.spC (.lf 31646837 57838054) (.lf 31646837 57838054)) (.spC (.lf 31462128 57130002) (.lf 31462128 57130002)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_27_p1 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 31189632 56189706) (.lf 31189632 56189706)) (.spC (.lf 30977044 55187507) (.lf 30977044 55187507))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_27_p2 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 30829376 54386015) (.lf 30829376 54386015)) (.spC (.lf 30709183 53724956) (.lf 30709183 53724956))) (.spC (.spC (.lf 30694466 53187598) (.lf 30694466 53187598)) (.spC (.lf 30679486 52738191) (.lf 30679486 52738191)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_27 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 32145213 59551098) (.lf 32145213 59551098)) (.spC (.lf 31895055 58675547) (.lf 31895055 58675547))) (.spC (.spC (.lf 31646837 57838054) (.lf 31646837 57838054)) (.spC (.lf 31462128 57130002) (.lf 31462128 57130002)))) (.spC (.spC (.lf 31189632 56189706) (.lf 31189632 56189706)) (.spC (.lf 30977044 55187507) (.lf 30977044 55187507)))) (.spC (.spC (.spC (.lf 30829376 54386015) (.lf 30829376 54386015)) (.spC (.lf 30709183 53724956) (.lf 30709183 53724956))) (.spC (.spC (.lf 30694466 53187598) (.lf 30694466 53187598)) (.spC (.lf 30679486 52738191) (.lf 30679486 52738191))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) c4_B8_sub_27_p0 c4_B8_sub_27_p1) c4_B8_sub_27_p2)

private theorem c4_B8_sub_28_p0 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 53337358 98794998) (.lf 53337358 98794998)) (.spC (.lf 53285270 97440729) (.lf 53285270 97440729))) (.spC (.spC (.lf 53389343 96451783) (.lf 53389343 96451783)) (.spC (.lf 53545910 95747232) (.lf 53545910 95747232)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_28_p1 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 53804312 95249366) (.lf 53804312 95249366)) (.spC (.lf 54067800 94827784) (.lf 54067800 94827784))) (.spC (.spC (.lf 54385694 94562018) (.lf 54385694 94562018)) (.spC (.lf 54758564 94402217) (.lf 54758564 94402217)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_28 :
    evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 53337358 98794998) (.lf 53337358 98794998)) (.spC (.lf 53285270 97440729) (.lf 53285270 97440729))) (.spC (.spC (.lf 53389343 96451783) (.lf 53389343 96451783)) (.spC (.lf 53545910 95747232) (.lf 53545910 95747232)))) (.spC (.spC (.spC (.lf 53804312 95249366) (.lf 53804312 95249366)) (.spC (.lf 54067800 94827784) (.lf 54067800 94827784))) (.spC (.spC (.lf 54385694 94562018) (.lf 54385694 94562018)) (.spC (.lf 54758564 94402217) (.lf 54758564 94402217))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B8_sub_28_p0 c4_B8_sub_28_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9929803 17537345) (.lf 11823394 20908859)) (.spT (.lf 9905513 17476179) (.lf 11794471 20839446))) (.lf 15632536 27640754)) (.spT (.spC (.spT (.lf 9837482 17377391) (.lf 11768203 20779137)) (.spT (.lf 9813512 17322595) (.lf 11739528 20716052))) (.lf 15579209 27511244))) (.spC (.spT (.spC (.spT (.lf 9789588 17265171) (.lf 11710909 20650355)) (.spT (.lf 9765699 17210562) (.lf 11682332 20587486))) (.lf 15526060 27397283)) (.spT (.spC (.spT (.lf 9746644 17155794) (.lf 11659537 20526129)) (.spT (.lf 9722825 17107043) (.lf 11631043 20469142))) (.lf 15480617 27276104)))) (.spC (.spC (.spT (.spC (.spT (.lf 9692995 17054834) (.lf 11595358 20406617)) (.spT (.lf 9674045 17004713) (.lf 11572689 20349944))) (.lf 15435395 27155746)) (.spT (.spC (.spT (.lf 9648945 16954260) (.lf 11542663 20290811)) (.spT (.lf 9630100 16814415) (.lf 11520119 20234451))) (.lf 15390218 27050333))) (.spC (.spT (.spC (.spT (.lf 9566478 16764163) (.lf 11497739 20177554)) (.spT (.lf 9543100 16716308) (.lf 11469641 20121358))) (.lf 15345305 26945448)) (.spT (.spC (.spT (.lf 9516626 16665036) (.lf 11437822 20060639)) (.spT (.lf 9502713 16614260) (.lf 11421101 20004899))) (.lf 15300392 26840651))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9479743 16568281) (.lf 11393494 19950724)) (.spT (.lf 9416827 16474884) (.lf 11371263 19895146))) (.lf 15255963 26722164)) (.spT (.spC (.spT (.lf 9394942 16429096) (.lf 11344835 19841410)) (.spT (.lf 9376663 16380556) (.lf 11322763 19786231))) (.lf 15226195 26632861))) (.spC (.spT (.spC (.spT (.lf 9358323 16338678) (.lf 11300616 19737692)) (.spT (.lf 9340098 16290280) (.lf 11278609 19682674))) (.lf 15181616 26528833)) (.spT (.spC (.spT (.lf 9282415 16204614) (.lf 11262077 19636028)) (.spT (.lf 9255274 16159764) (.lf 11229147 19581145))) (.lf 15144588 26432560)))) (.spC (.spC (.spT (.spC (.spT (.lf 9232758 16116300) (.lf 11201830 19529358)) (.spT (.lf 9214708 16073698) (.lf 11179930 19480083))) (.lf 15107746 26336730)) (.spT (.spC (.spT (.lf 9201236 16026904) (.lf 11163585 19428309)) (.spT (.lf 9183230 15984406) (.lf 11141739 19379154))) (.lf 15070898 26240925))) (.spC (.spT (.spC (.spT (.lf 9160865 15897750) (.lf 11114603 19327647)) (.spT (.lf 9099571 15866337) (.lf 11092810 19289509))) (.lf 15034193 26145464)) (.spT (.spC (.spT (.lf 9083258 15816886) (.lf 11072924 19233921)) (.spT (.lf 9065620 15775144) (.lf 11051423 19185544))) (.lf 14990190 26057459)))))) = true) ∧
    (evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9048765 15692053) (.lf 11030875 19139201)) (.spT (.lf 9031160 15666610) (.lf 11009414 19085549))) (.lf 14962320 25972655)) (.spT (.spC (.spT (.lf 9013538 15609803) (.lf 10987933 19043532)) (.spT (.lf 8995968 15573658) (.lf 10966514 19000694))) (.lf 14933125 25885070))) (.spC (.spT (.spC (.spT (.lf 8978389 15536683) (.lf 10945084 18957022)) (.spT (.lf 8939535 15468631) (.lf 10923728 18903631))) (.lf 14889404 25797614)) (.spT (.spC (.spT (.lf 8909499 15408933) (.lf 10913071 18861897)) (.spT (.lf 8892098 15383706) (.lf 10891756 18829925))) (.lf 14860351 25710457)))) (.spC (.spC (.spT (.spC (.spT (.lf 8874831 15338352) (.lf 10870607 18777879)) (.spT (.lf 8857464 15302536) (.lf 10849333 18735333))) (.lf 14831496 25623777)) (.spT (.spC (.spT (.lf 8840181 15260942) (.lf 10828164 18687041)) (.spT (.lf 8822847 15193598) (.lf 10806932 18655193))) (.lf 14802557 25551428))) (.spC (.spT (.spC (.spT (.lf 8814341 15151698) (.lf 10796513 18609956)) (.spT (.lf 8776012 15126600) (.lf 10775343 18557032))) (.lf 14759288 25464864)) (.spT (.spC (.spT (.lf 8775555 15076612) (.lf 10749005 18519653)) (.spT (.lf 8720685 15039413) (.lf 10733151 18477376))) (.lf 14737689 25385667))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8703633 15004415) (.lf 10712163 18435655)) (.spT (.lf 8686500 14927233) (.lf 10691076 18393481))) (.lf 14701632 25305958)) (.spT (.spC (.spT (.lf 8678100 14893403) (.lf 10680739 18356299)) (.spT (.lf 8669550 14854724) (.lf 10670216 18314208))) (.lf 14672946 25234243))) (.spC (.spT (.spC (.spT (.lf 8652634 14824434) (.lf 10649396 18277167)) (.spT (.lf 8635568 14789234) (.lf 10628391 18235158))) (.lf 14644316 25162695)) (.spT (.spC (.spT (.lf 8619706 14762698) (.lf 10608869 18202292)) (.spT (.lf 8561478 14686547) (.lf 10588108 18160770))) (.lf 14630029 25091259)))) (.spC (.spC (.spT (.spC (.spT (.lf 8548822 14647038) (.lf 10572457 18116125)) (.spT (.lf 8540449 14619371) (.lf 10562102 18085060))) (.lf 14594094 25019348)) (.spT (.spC (.spT (.lf 8527226 14583899) (.lf 10545748 18044223)) (.spT (.lf 8510684 14549697) (.lf 10525291 18003308))) (.lf 14572727 24948123))) (.spC (.spT (.spC (.spT (.lf 8502365 14523182) (.lf 10515002 17973417)) (.spT (.lf 8485856 14489047) (.lf 10494585 17932582))) (.lf 14544347 24884290)) (.spT (.spC (.spT (.lf 8432503 14458796) (.lf 10479227 17897292)) (.spT (.lf 8416097 14429807) (.lf 10458839 17861614))) (.lf 14523063 24813342)))))) = true) ∧
    (evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 32145213 59551098) (.lf 32145213 59551098)) (.spC (.lf 31895055 58675547) (.lf 31895055 58675547))) (.spC (.spC (.lf 31646837 57838054) (.lf 31646837 57838054)) (.spC (.lf 31462128 57130002) (.lf 31462128 57130002)))) (.spC (.spC (.lf 31189632 56189706) (.lf 31189632 56189706)) (.spC (.lf 30977044 55187507) (.lf 30977044 55187507)))) (.spC (.spC (.spC (.lf 30829376 54386015) (.lf 30829376 54386015)) (.spC (.lf 30709183 53724956) (.lf 30709183 53724956))) (.spC (.spC (.lf 30694466 53187598) (.lf 30694466 53187598)) (.spC (.lf 30679486 52738191) (.lf 30679486 52738191))))) = true) ∧
    (evalC4Tree fn4_B8_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 53337358 98794998) (.lf 53337358 98794998)) (.spC (.lf 53285270 97440729) (.lf 53285270 97440729))) (.spC (.spC (.lf 53389343 96451783) (.lf 53389343 96451783)) (.spC (.lf 53545910 95747232) (.lf 53545910 95747232)))) (.spC (.spC (.spC (.lf 53804312 95249366) (.lf 53804312 95249366)) (.spC (.lf 54067800 94827784) (.lf 54067800 94827784))) (.spC (.spC (.lf 54385694 94562018) (.lf 54385694 94562018)) (.spC (.lf 54758564 94402217) (.lf 54758564 94402217))))) = true) :=
  ⟨c4_B8_sub_25, c4_B8_sub_26, c4_B8_sub_27, c4_B8_sub_28⟩
