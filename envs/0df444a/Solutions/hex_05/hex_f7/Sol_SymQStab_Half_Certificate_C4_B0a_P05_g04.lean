-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P05_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:11:45.897867+00:00
-- url     : https://prove2.me/submissions/3634fbf8-548a-4423-8a24-23139236d53f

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_91_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 188943198 188943198) (.lf 227915113 227915113)) (.spT (.lf 190036150 190036150) (.lf 229395857 229395857))) (.spC (.spT (.lf 266887028 266887028) (.lf 278103693 295127139)) (.spT (.lf 268755563 268755563) (.lf 280146570 297033824)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_91_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 191152351 191152351) (.lf 230889956 230889956)) (.spT (.lf 192285546 192285546) (.lf 232392035 232392035))) (.spC (.spT (.lf 270627561 270627561) (.lf 282208196 299016837)) (.spT (.lf 272498525 272498525) (.lf 284417262 301225903)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_91_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 193430947 193430947) (.lf 233898076 233898076)) (.spT (.lf 194584867 194584867) (.lf 235405066 235405066))) (.spC (.spT (.lf 274365205 274365205) (.lf 286228242 303245310)) (.spT (.lf 276225265 276225265) (.lf 288194481 305211550)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_91_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 195744445 195744445) (.lf 236910742 236910742)) (.spT (.lf 196907456 196907456) (.lf 238413409 238413409))) (.spC (.spT (.lf 278077039 278077039) (.lf 290168454 307246763)) (.spT (.lf 279919363 279919363) (.lf 292161760 309240069)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_91_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198072160 198072160) (.lf 239911803 239911803)) (.spT (.lf 199237198 199237198) (.lf 241404989 241404989))) (.spC (.spT (.lf 281751446 281751446) (.lf 294313328 311285901)) (.spT (.lf 283572780 283572780) (.lf 296331147 313303720)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_91_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200401507 200401507) (.lf 242892288 242892288)) (.spT (.lf 201564259 201564259) (.lf 244373219 244373219))) (.spC (.spT (.lf 285383069 285383069) (.lf 298075445 315102692)) (.spT (.lf 287182179 287182179) (.lf 300119057 317146304)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_91_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 202724812 202724812) (.lf 245847455 245847455)) (.spT (.lf 203882673 203882673) (.lf 247314787 247314787))) (.spC (.spT (.lf 288970097 288970097) (.lf 302023959 319117439)) (.spT (.lf 290746902 290746902) (.lf 303946736 321040217)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_91_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 205037465 205037465) (.lf 248775104 248775104)) (.spT (.lf 206188910 206188910) (.lf 250228365 250228365))) (.spC (.spT (.lf 292512743 292512743) (.lf 305884639 322898311)) (.spT (.lf 294267820 294267820) (.lf 307682198 324995464)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_91 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 188943198 188943198) (.lf 227915113 227915113)) (.spT (.lf 190036150 190036150) (.lf 229395857 229395857))) (.spC (.spT (.lf 266887028 266887028) (.lf 278103693 295127139)) (.spT (.lf 268755563 268755563) (.lf 280146570 297033824)))) (.spT (.spC (.spT (.lf 191152351 191152351) (.lf 230889956 230889956)) (.spT (.lf 192285546 192285546) (.lf 232392035 232392035))) (.spC (.spT (.lf 270627561 270627561) (.lf 282208196 299016837)) (.spT (.lf 272498525 272498525) (.lf 284417262 301225903))))) (.spC (.spT (.spC (.spT (.lf 193430947 193430947) (.lf 233898076 233898076)) (.spT (.lf 194584867 194584867) (.lf 235405066 235405066))) (.spC (.spT (.lf 274365205 274365205) (.lf 286228242 303245310)) (.spT (.lf 276225265 276225265) (.lf 288194481 305211550)))) (.spT (.spC (.spT (.lf 195744445 195744445) (.lf 236910742 236910742)) (.spT (.lf 196907456 196907456) (.lf 238413409 238413409))) (.spC (.spT (.lf 278077039 278077039) (.lf 290168454 307246763)) (.spT (.lf 279919363 279919363) (.lf 292161760 309240069)))))) (.spC (.spC (.spT (.spC (.spT (.lf 198072160 198072160) (.lf 239911803 239911803)) (.spT (.lf 199237198 199237198) (.lf 241404989 241404989))) (.spC (.spT (.lf 281751446 281751446) (.lf 294313328 311285901)) (.spT (.lf 283572780 283572780) (.lf 296331147 313303720)))) (.spT (.spC (.spT (.lf 200401507 200401507) (.lf 242892288 242892288)) (.spT (.lf 201564259 201564259) (.lf 244373219 244373219))) (.spC (.spT (.lf 285383069 285383069) (.lf 298075445 315102692)) (.spT (.lf 287182179 287182179) (.lf 300119057 317146304))))) (.spC (.spT (.spC (.spT (.lf 202724812 202724812) (.lf 245847455 245847455)) (.spT (.lf 203882673 203882673) (.lf 247314787 247314787))) (.spC (.spT (.lf 288970097 288970097) (.lf 302023959 319117439)) (.spT (.lf 290746902 290746902) (.lf 303946736 321040217)))) (.spT (.spC (.spT (.lf 205037465 205037465) (.lf 248775104 248775104)) (.spT (.lf 206188910 206188910) (.lf 250228365 250228365))) (.spC (.spT (.lf 292512743 292512743) (.lf 305884639 322898311)) (.spT (.lf 294267820 294267820) (.lf 307682198 324995464))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B0a_sub_91_p0 c4_B0a_sub_91_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B0a_sub_91_p2 c4_B0a_sub_91_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B0a_sub_91_p4 c4_B0a_sub_91_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B0a_sub_91_p6 c4_B0a_sub_91_p7)))

private theorem c4_B0a_sub_92_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 352243394 379969851) (.lf 352243394 379969851)) (.lf 424362192 464614545)) (.spT (.spC (.lf 357963882 385403418) (.lf 357963882 385403418)) (.lf 431253901 471808493))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_92_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 495588292 551859075) (.lf 530839342 595404489)) (.spT (.lf 504368399 560492235) (.lf 540243976 604809123))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_92_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 363604575 391112387) (.lf 363604575 391112387)) (.lf 438049477 478879008)) (.spT (.lf 368970112 396582768) (.lf 445308756 486439713))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_92_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 512187900 569005615) (.lf 548619675 614009573)) (.spT (.lf 520253851 577206561) (.lf 557259355 622919243))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_92_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 374252623 401843274) (.lf 451684201 492986693)) (.spT (.lf 379409648 406909003) (.lf 457908195 499308335))) (.spC (.spT (.lf 527819053 584973680) (.lf 565362668 631351086)) (.spT (.lf 535619335 593200421) (.lf 573717781 640263207)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_92_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 384231039 412298829) (.lf 464227361 505973278)) (.spT (.lf 389142547 417128417) (.lf 470161438 512000279))) (.spC (.spT (.lf 543010920 600281469) (.lf 581635128 647993726)) (.spT (.lf 550485996 608203352) (.lf 589641904 656572415)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_92 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 352243394 379969851) (.lf 352243394 379969851)) (.lf 424362192 464614545)) (.spT (.spC (.lf 357963882 385403418) (.lf 357963882 385403418)) (.lf 431253901 471808493))) (.spC (.spT (.lf 495588292 551859075) (.lf 530839342 595404489)) (.spT (.lf 504368399 560492235) (.lf 540243976 604809123)))) (.spT (.spC (.spT (.spC (.lf 363604575 391112387) (.lf 363604575 391112387)) (.lf 438049477 478879008)) (.spT (.lf 368970112 396582768) (.lf 445308756 486439713))) (.spC (.spT (.lf 512187900 569005615) (.lf 548619675 614009573)) (.spT (.lf 520253851 577206561) (.lf 557259355 622919243))))) (.spC (.spT (.spC (.spT (.lf 374252623 401843274) (.lf 451684201 492986693)) (.spT (.lf 379409648 406909003) (.lf 457908195 499308335))) (.spC (.spT (.lf 527819053 584973680) (.lf 565362668 631351086)) (.spT (.lf 535619335 593200421) (.lf 573717781 640263207)))) (.spT (.spC (.spT (.lf 384231039 412298829) (.lf 464227361 505973278)) (.spT (.lf 389142547 417128417) (.lf 470161438 512000279))) (.spC (.spT (.lf 543010920 600281469) (.lf 581635128 647993726)) (.spT (.lf 550485996 608203352) (.lf 589641904 656572415)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0a_sub_92_p0 c4_B0a_sub_92_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0a_sub_92_p2 c4_B0a_sub_92_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B0a_sub_92_p4 c4_B0a_sub_92_p5))

private theorem c4_B0a_sub_93_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 673962535 780968914) (.lf 673962535 780968914)) (.spC (.lf 808755043 967939165) (.lf 808755043 967939165))) (.spT (.spC (.lf 697410536 804297333) (.lf 697410536 804297333)) (.spC (.lf 836892643 996272706) (.lf 836892643 996272706)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_93_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 940691822 1162116795) (.lf 1068077173 1360054033)) (.spT (.lf 971924266 1195630113) (.lf 1103813781 1398537058))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_93_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 718932451 827693611) (.lf 718932451 827693611)) (.lf 862718941 1024047205)) (.spT (.spC (.lf 739219159 848849804) (.lf 739219159 848849804)) (.lf 887062991 1050744069))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_93_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 1002369946 1227104234) (.lf 1138390920 1436367271)) (.spT (.lf 1032336662 1258207483) (.lf 1169981550 1471126919))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_93 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 673962535 780968914) (.lf 673962535 780968914)) (.spC (.lf 808755043 967939165) (.lf 808755043 967939165))) (.spT (.spC (.lf 697410536 804297333) (.lf 697410536 804297333)) (.spC (.lf 836892643 996272706) (.lf 836892643 996272706)))) (.spC (.spT (.lf 940691822 1162116795) (.lf 1068077173 1360054033)) (.spT (.lf 971924266 1195630113) (.lf 1103813781 1398537058)))) (.spT (.spC (.spT (.spC (.lf 718932451 827693611) (.lf 718932451 827693611)) (.lf 862718941 1024047205)) (.spT (.spC (.lf 739219159 848849804) (.lf 739219159 848849804)) (.lf 887062991 1050744069))) (.spC (.spT (.lf 1002369946 1227104234) (.lf 1138390920 1436367271)) (.spT (.lf 1032336662 1258207483) (.lf 1169981550 1471126919))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0a_sub_93_p0 c4_B0a_sub_93_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0a_sub_93_p2 c4_B0a_sub_93_p3))

private theorem c4_B0a_sub_94_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1193074537 1566691886) (.lf 1251750334 1674264181)) (.lf 1270359110 1696594712)) (.spC (.lf 1486103775 2122482774) (.lf 1515707436 2149126069))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_94_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1271925835 1654249272) (.lf 1334479564 1763718299)) (.lf 1352977301 1787501103)) (.spC (.lf 1582267925 2227584615) (.lf 1607383289 2255839400))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_94_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1741536770 2645845756) (.lf 1766197202 2673057268)) (.spC (.lf 1931283433 3169699119) (.lf 1961938726 3202270367))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_94_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1839651517 2750270788) (.spT (.lf 1863006468 2771829204) (.lf 1921225420 2906460531))) (.spC (.spT (.lf 1990210142 3133383339) (.lf 2046159825 3285246763)) (.spT (.lf 2039424043 3184368149) (.lf 2154090455 3487415095)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_94 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 1193074537 1566691886) (.lf 1251750334 1674264181)) (.lf 1270359110 1696594712)) (.spC (.lf 1486103775 2122482774) (.lf 1515707436 2149126069))) (.spT (.spC (.spT (.lf 1271925835 1654249272) (.lf 1334479564 1763718299)) (.lf 1352977301 1787501103)) (.spC (.lf 1582267925 2227584615) (.lf 1607383289 2255839400)))) (.spC (.spT (.spC (.lf 1741536770 2645845756) (.lf 1766197202 2673057268)) (.spC (.lf 1931283433 3169699119) (.lf 1961938726 3202270367))) (.spT (.spC (.lf 1839651517 2750270788) (.spT (.lf 1863006468 2771829204) (.lf 1921225420 2906460531))) (.spC (.spT (.lf 1990210142 3133383339) (.lf 2046159825 3285246763)) (.spT (.lf 2039424043 3184368149) (.lf 2154090455 3487415095)))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B0a_sub_94_p0 c4_B0a_sub_94_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B0a_sub_94_p2 c4_B0a_sub_94_p3))

theorem c4_B0a_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 188943198 188943198) (.lf 227915113 227915113)) (.spT (.lf 190036150 190036150) (.lf 229395857 229395857))) (.spC (.spT (.lf 266887028 266887028) (.lf 278103693 295127139)) (.spT (.lf 268755563 268755563) (.lf 280146570 297033824)))) (.spT (.spC (.spT (.lf 191152351 191152351) (.lf 230889956 230889956)) (.spT (.lf 192285546 192285546) (.lf 232392035 232392035))) (.spC (.spT (.lf 270627561 270627561) (.lf 282208196 299016837)) (.spT (.lf 272498525 272498525) (.lf 284417262 301225903))))) (.spC (.spT (.spC (.spT (.lf 193430947 193430947) (.lf 233898076 233898076)) (.spT (.lf 194584867 194584867) (.lf 235405066 235405066))) (.spC (.spT (.lf 274365205 274365205) (.lf 286228242 303245310)) (.spT (.lf 276225265 276225265) (.lf 288194481 305211550)))) (.spT (.spC (.spT (.lf 195744445 195744445) (.lf 236910742 236910742)) (.spT (.lf 196907456 196907456) (.lf 238413409 238413409))) (.spC (.spT (.lf 278077039 278077039) (.lf 290168454 307246763)) (.spT (.lf 279919363 279919363) (.lf 292161760 309240069)))))) (.spC (.spC (.spT (.spC (.spT (.lf 198072160 198072160) (.lf 239911803 239911803)) (.spT (.lf 199237198 199237198) (.lf 241404989 241404989))) (.spC (.spT (.lf 281751446 281751446) (.lf 294313328 311285901)) (.spT (.lf 283572780 283572780) (.lf 296331147 313303720)))) (.spT (.spC (.spT (.lf 200401507 200401507) (.lf 242892288 242892288)) (.spT (.lf 201564259 201564259) (.lf 244373219 244373219))) (.spC (.spT (.lf 285383069 285383069) (.lf 298075445 315102692)) (.spT (.lf 287182179 287182179) (.lf 300119057 317146304))))) (.spC (.spT (.spC (.spT (.lf 202724812 202724812) (.lf 245847455 245847455)) (.spT (.lf 203882673 203882673) (.lf 247314787 247314787))) (.spC (.spT (.lf 288970097 288970097) (.lf 302023959 319117439)) (.spT (.lf 290746902 290746902) (.lf 303946736 321040217)))) (.spT (.spC (.spT (.lf 205037465 205037465) (.lf 248775104 248775104)) (.spT (.lf 206188910 206188910) (.lf 250228365 250228365))) (.spC (.spT (.lf 292512743 292512743) (.lf 305884639 322898311)) (.spT (.lf 294267820 294267820) (.lf 307682198 324995464))))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 352243394 379969851) (.lf 352243394 379969851)) (.lf 424362192 464614545)) (.spT (.spC (.lf 357963882 385403418) (.lf 357963882 385403418)) (.lf 431253901 471808493))) (.spC (.spT (.lf 495588292 551859075) (.lf 530839342 595404489)) (.spT (.lf 504368399 560492235) (.lf 540243976 604809123)))) (.spT (.spC (.spT (.spC (.lf 363604575 391112387) (.lf 363604575 391112387)) (.lf 438049477 478879008)) (.spT (.lf 368970112 396582768) (.lf 445308756 486439713))) (.spC (.spT (.lf 512187900 569005615) (.lf 548619675 614009573)) (.spT (.lf 520253851 577206561) (.lf 557259355 622919243))))) (.spC (.spT (.spC (.spT (.lf 374252623 401843274) (.lf 451684201 492986693)) (.spT (.lf 379409648 406909003) (.lf 457908195 499308335))) (.spC (.spT (.lf 527819053 584973680) (.lf 565362668 631351086)) (.spT (.lf 535619335 593200421) (.lf 573717781 640263207)))) (.spT (.spC (.spT (.lf 384231039 412298829) (.lf 464227361 505973278)) (.spT (.lf 389142547 417128417) (.lf 470161438 512000279))) (.spC (.spT (.lf 543010920 600281469) (.lf 581635128 647993726)) (.spT (.lf 550485996 608203352) (.lf 589641904 656572415)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 673962535 780968914) (.lf 673962535 780968914)) (.spC (.lf 808755043 967939165) (.lf 808755043 967939165))) (.spT (.spC (.lf 697410536 804297333) (.lf 697410536 804297333)) (.spC (.lf 836892643 996272706) (.lf 836892643 996272706)))) (.spC (.spT (.lf 940691822 1162116795) (.lf 1068077173 1360054033)) (.spT (.lf 971924266 1195630113) (.lf 1103813781 1398537058)))) (.spT (.spC (.spT (.spC (.lf 718932451 827693611) (.lf 718932451 827693611)) (.lf 862718941 1024047205)) (.spT (.spC (.lf 739219159 848849804) (.lf 739219159 848849804)) (.lf 887062991 1050744069))) (.spC (.spT (.lf 1002369946 1227104234) (.lf 1138390920 1436367271)) (.spT (.lf 1032336662 1258207483) (.lf 1169981550 1471126919))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 1193074537 1566691886) (.lf 1251750334 1674264181)) (.lf 1270359110 1696594712)) (.spC (.lf 1486103775 2122482774) (.lf 1515707436 2149126069))) (.spT (.spC (.spT (.lf 1271925835 1654249272) (.lf 1334479564 1763718299)) (.lf 1352977301 1787501103)) (.spC (.lf 1582267925 2227584615) (.lf 1607383289 2255839400)))) (.spC (.spT (.spC (.lf 1741536770 2645845756) (.lf 1766197202 2673057268)) (.spC (.lf 1931283433 3169699119) (.lf 1961938726 3202270367))) (.spT (.spC (.lf 1839651517 2750270788) (.spT (.lf 1863006468 2771829204) (.lf 1921225420 2906460531))) (.spC (.spT (.lf 1990210142 3133383339) (.lf 2046159825 3285246763)) (.spT (.lf 2039424043 3184368149) (.lf 2154090455 3487415095)))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B0a_sub_91, c4_B0a_sub_92, c4_B0a_sub_93, c4_B0a_sub_94, c4_B0a_bot_s1_0⟩
