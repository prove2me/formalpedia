-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:06.019926+00:00
-- url     : https://prove2.me/submissions/83d3c4f9-0c0a-42ee-8ea8-bc8dd76a38a6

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_41_p0 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11042283 11042283) (.lf 10665847 13970608)) (.spT (.lf 11027342 11027342) (.lf 10655411 13954953))) (.lf 13280583 17410162)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p1 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11012462 11012462) (.lf 10645228 13937823)) (.spT (.lf 10997644 10997644) (.lf 10629664 13917072))) (.lf 13267639 17384274)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p2 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23757049 31179578) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p3 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10982886 10982886) (.lf 10623082 13899765)) (.spT (.lf 10968187 10968187) (.lf 10612718 13884219))) (.lf 13252955 17352766)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p4 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10953549 10953549) (.lf 10602475 13867900)) (.spT (.lf 10938970 10938970) (.lf 10586959 13852384))) (.lf 13227246 17314203)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p5 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23794607 31187563) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p6 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10924450 10924450) (.lf 10586684 13832493)) (.spT (.lf 10909989 10909989) (.lf 10566128 13822215))) (.lf 13207861 17279161)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p7 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10895586 10895586) (.lf 10555859 13799903)) (.spT (.lf 10881241 10881241) (.lf 10545591 13789635))) (.lf 13195025 17253490)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p8 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23759734 31132189) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p9 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10866953 10866953) (.lf 10540412 13773828)) (.spT (.lf 10852723 10852723) (.lf 10519905 13753321))) (.lf 13175716 17222361)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p10 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10838550 10838550) (.lf 10519915 13741305)) (.spT (.lf 10824434 10824434) (.lf 10504550 13720819))) (.lf 13162899 17196727)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p11 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23724964 31067932) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p12 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10810373 10810373) (.lf 10494259 13709049)) (.spT (.lf 10796369 10796369) (.lf 10473802 13683478))) (.lf 13143595 17174745)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p13 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10782420 10782420) (.lf 10468713 13680388)) (.spT (.lf 10768527 10768527) (.lf 10453408 13665083))) (.lf 13111600 17142750)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p14 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23762177 31084817) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p15 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10754689 10754689) (.lf 10443167 13651839)) (.spT (.lf 10740905 10740905) (.lf 10432979 13641650))) (.lf 13092365 17119310)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p16 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10727175 10727175) (.lf 10417726 13622507)) (.spT (.lf 10713500 10713500) (.lf 10397378 13597073))) (.lf 13073224 17100169)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p17 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23692629 31001429) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p18 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10699878 10699878) (.lf 10397438 13602359)) (.spT (.lf 10686310 10686310) (.lf 10372066 13566838))) (.lf 13041397 17061406)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p19 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10672795 10672795) (.lf 10372036 13572978)) (.spT (.lf 10659333 10659333) (.lf 10361917 13562858))) (.lf 13003190 17016831)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p20 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23646490 30961066) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p21 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10645923 10645923) (.lf 10341361 13535784)) (.spT (.lf 10632565 10632565) (.lf 10331292 13530749))) (.lf 13003227 17025456)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p22 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10619259 10619259) (.lf 10321104 13515294)) (.spT (.lf 10606005 10606005) (.lf 10301025 13490194))) (.lf 12965132 16974662)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_41_p23 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23577281 30949531) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_41 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11042283 11042283) (.lf 10665847 13970608)) (.spT (.lf 11027342 11027342) (.lf 10655411 13954953))) (.lf 13280583 17410162)) (.spT (.spC (.spT (.lf 11012462 11012462) (.lf 10645228 13937823)) (.spT (.lf 10997644 10997644) (.lf 10629664 13917072))) (.lf 13267639 17384274))) (.lf 23757049 31179578)) (.spT (.spC (.spT (.spC (.spT (.lf 10982886 10982886) (.lf 10623082 13899765)) (.spT (.lf 10968187 10968187) (.lf 10612718 13884219))) (.lf 13252955 17352766)) (.spT (.spC (.spT (.lf 10953549 10953549) (.lf 10602475 13867900)) (.spT (.lf 10938970 10938970) (.lf 10586959 13852384))) (.lf 13227246 17314203))) (.lf 23794607 31187563))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10924450 10924450) (.lf 10586684 13832493)) (.spT (.lf 10909989 10909989) (.lf 10566128 13822215))) (.lf 13207861 17279161)) (.spT (.spC (.spT (.lf 10895586 10895586) (.lf 10555859 13799903)) (.spT (.lf 10881241 10881241) (.lf 10545591 13789635))) (.lf 13195025 17253490))) (.lf 23759734 31132189)) (.spT (.spC (.spT (.spC (.spT (.lf 10866953 10866953) (.lf 10540412 13773828)) (.spT (.lf 10852723 10852723) (.lf 10519905 13753321))) (.lf 13175716 17222361)) (.spT (.spC (.spT (.lf 10838550 10838550) (.lf 10519915 13741305)) (.spT (.lf 10824434 10824434) (.lf 10504550 13720819))) (.lf 13162899 17196727))) (.lf 23724964 31067932)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10810373 10810373) (.lf 10494259 13709049)) (.spT (.lf 10796369 10796369) (.lf 10473802 13683478))) (.lf 13143595 17174745)) (.spT (.spC (.spT (.lf 10782420 10782420) (.lf 10468713 13680388)) (.spT (.lf 10768527 10768527) (.lf 10453408 13665083))) (.lf 13111600 17142750))) (.lf 23762177 31084817)) (.spT (.spC (.spT (.spC (.spT (.lf 10754689 10754689) (.lf 10443167 13651839)) (.spT (.lf 10740905 10740905) (.lf 10432979 13641650))) (.lf 13092365 17119310)) (.spT (.spC (.spT (.lf 10727175 10727175) (.lf 10417726 13622507)) (.spT (.lf 10713500 10713500) (.lf 10397378 13597073))) (.lf 13073224 17100169))) (.lf 23692629 31001429))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10699878 10699878) (.lf 10397438 13602359)) (.spT (.lf 10686310 10686310) (.lf 10372066 13566838))) (.lf 13041397 17061406)) (.spT (.spC (.spT (.lf 10672795 10672795) (.lf 10372036 13572978)) (.spT (.lf 10659333 10659333) (.lf 10361917 13562858))) (.lf 13003190 17016831))) (.lf 23646490 30961066)) (.spT (.spC (.spT (.spC (.spT (.lf 10645923 10645923) (.lf 10341361 13535784)) (.spT (.lf 10632565 10632565) (.lf 10331292 13530749))) (.lf 13003227 17025456)) (.spT (.spC (.spT (.lf 10619259 10619259) (.lf 10321104 13515294)) (.spT (.lf 10606005 10606005) (.lf 10301025 13490194))) (.lf 12965132 16974662))) (.lf 23577281 30949531))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩) (by decide +kernel) c4_B5_sub_41_p0 c4_B5_sub_41_p1) c4_B5_sub_41_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩) (by decide +kernel) c4_B5_sub_41_p3 c4_B5_sub_41_p4) c4_B5_sub_41_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩) (by decide +kernel) c4_B5_sub_41_p6 c4_B5_sub_41_p7) c4_B5_sub_41_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩) (by decide +kernel) c4_B5_sub_41_p9 c4_B5_sub_41_p10) c4_B5_sub_41_p11))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩) (by decide +kernel) c4_B5_sub_41_p12 c4_B5_sub_41_p13) c4_B5_sub_41_p14) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩) (by decide +kernel) c4_B5_sub_41_p15 c4_B5_sub_41_p16) c4_B5_sub_41_p17)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩) (by decide +kernel) c4_B5_sub_41_p18 c4_B5_sub_41_p19) c4_B5_sub_41_p20) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩) (by decide +kernel) c4_B5_sub_41_p21 c4_B5_sub_41_p22) c4_B5_sub_41_p23))))

private theorem c4_B5_sub_42_p0 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 40230087 55581368) (.lf 40230087 55581368)) (.spC (.lf 40034225 54993782) (.lf 40034225 54993782))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_42_p1 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 39800712 54488191) (.lf 39800712 54488191)) (.spC (.lf 39645544 54061478) (.spC (.lf 39606827 53945329) (.lf 39606827 53945329)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_42_p2 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 39569312 53755199) (.lf 39569312 53755199)) (.spC (.lf 39530671 53600631) (.lf 39530671 53600631))) (.spC (.spC (.lf 39472877 53427213) (.lf 39472877 53427213)) (.spC (.lf 39434348 53273098) (.lf 39434348 53273098)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_42_p3 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 39415159 53138547) (.lf 39415159 53138547)) (.spC (.lf 39376705 53003958) (.lf 39376705 53003958))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_42_p4 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41202470 41202470) (.lf 39357478 52907815)) (.spT (.lf 41160696 41160696) (.lf 39357478 52850162))) (.spC (.spT (.lf 41120716 41120716) (.lf 39357459 52811652)) (.spT (.lf 41082474 41082474) (.lf 39357459 52754027)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_42_p5 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41045913 41045913) (.lf 39339141 52701436)) (.spT (.lf 41010980 41010980) (.lf 39339141 52643810))) (.spC (.spT (.lf 40977624 40977624) (.lf 39339141 52605393)) (.spT (.lf 40945795 40945795) (.lf 39339141 52547767)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_42_p6 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40915447 40915447) (.lf 39339141 52509350)) (.spT (.lf 40886534 40886534) (.lf 39339141 52470933))) (.spC (.spT (.lf 40859012 40859012) (.lf 39339131 52432525)) (.spT (.lf 40832841 40832841) (.lf 39358349 52394089)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_42_p7 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40807980 40807980) (.lf 39358349 52355625)) (.spT (.lf 40784390 40784390) (.lf 39358349 52317189))) (.spC (.spT (.lf 40762035 40762035) (.lf 39377567 52297981)) (.spT (.lf 40740878 40740878) (.lf 39377567 52259526)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_42_p8 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40720885 40720885) (.lf 39377567 52221081)) (.spT (.lf 40702024 40702024) (.lf 39396804 52201844))) (.spC (.spT (.lf 40684262 40684262) (.lf 39396794 52163371)) (.spT (.lf 40667569 40667569) (.lf 39416040 52144125)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_42_p9 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40651914 40651914) (.lf 39415862 52124972)) (.spT (.lf 40637271 40637271) (.lf 39435118 52086461))) (.spC (.spT (.lf 40623610 40623610) (.lf 39454373 52067206)) (.spT (.lf 40610906 40610906) (.lf 39454373 52047941)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_42_p10 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40599133 40599133) (.lf 39473638 52028657)) (.spT (.lf 40588267 40588267) (.lf 39492922 52009373))) (.spC (.spT (.lf 40578282 40578282) (.lf 39512215 51990071)) (.spT (.lf 40569157 40569157) (.lf 39512215 51970778)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_42_p11 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40560870 40560870) (.lf 39531470 51951456)) (.spT (.lf 40553397 40553397) (.lf 39550782 51951456))) (.spC (.spT (.lf 40546720 40546720) (.lf 39570094 51932135)) (.spT (.lf 40540818 40540818) (.lf 39589425 51912804)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_42_p12 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40535670 40535670) (.lf 39608784 51912795)) (.spT (.lf 40531259 40531259) (.lf 39628124 51912795))) (.spC (.spT (.lf 40527567 40527567) (.lf 39570028 51854699)) (.spT (.lf 40524575 40524575) (.lf 39570028 51893304)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_42 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 40230087 55581368) (.lf 40230087 55581368)) (.spC (.lf 40034225 54993782) (.lf 40034225 54993782))) (.spC (.spC (.lf 39800712 54488191) (.lf 39800712 54488191)) (.spC (.lf 39645544 54061478) (.spC (.lf 39606827 53945329) (.lf 39606827 53945329))))) (.spC (.spC (.spC (.spC (.lf 39569312 53755199) (.lf 39569312 53755199)) (.spC (.lf 39530671 53600631) (.lf 39530671 53600631))) (.spC (.spC (.lf 39472877 53427213) (.lf 39472877 53427213)) (.spC (.lf 39434348 53273098) (.lf 39434348 53273098)))) (.spC (.spC (.spC (.lf 39415159 53138547) (.lf 39415159 53138547)) (.spC (.lf 39376705 53003958) (.lf 39376705 53003958))) (.spC (.spC (.spT (.lf 41202470 41202470) (.lf 39357478 52907815)) (.spT (.lf 41160696 41160696) (.lf 39357478 52850162))) (.spC (.spT (.lf 41120716 41120716) (.lf 39357459 52811652)) (.spT (.lf 41082474 41082474) (.lf 39357459 52754027))))))) (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41045913 41045913) (.lf 39339141 52701436)) (.spT (.lf 41010980 41010980) (.lf 39339141 52643810))) (.spC (.spT (.lf 40977624 40977624) (.lf 39339141 52605393)) (.spT (.lf 40945795 40945795) (.lf 39339141 52547767)))) (.spC (.spC (.spT (.lf 40915447 40915447) (.lf 39339141 52509350)) (.spT (.lf 40886534 40886534) (.lf 39339141 52470933))) (.spC (.spT (.lf 40859012 40859012) (.lf 39339131 52432525)) (.spT (.lf 40832841 40832841) (.lf 39358349 52394089))))) (.spC (.spC (.spC (.spT (.lf 40807980 40807980) (.lf 39358349 52355625)) (.spT (.lf 40784390 40784390) (.lf 39358349 52317189))) (.spC (.spT (.lf 40762035 40762035) (.lf 39377567 52297981)) (.spT (.lf 40740878 40740878) (.lf 39377567 52259526)))) (.spC (.spC (.spT (.lf 40720885 40720885) (.lf 39377567 52221081)) (.spT (.lf 40702024 40702024) (.lf 39396804 52201844))) (.spC (.spT (.lf 40684262 40684262) (.lf 39396794 52163371)) (.spT (.lf 40667569 40667569) (.lf 39416040 52144125)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40651914 40651914) (.lf 39415862 52124972)) (.spT (.lf 40637271 40637271) (.lf 39435118 52086461))) (.spC (.spT (.lf 40623610 40623610) (.lf 39454373 52067206)) (.spT (.lf 40610906 40610906) (.lf 39454373 52047941)))) (.spC (.spC (.spT (.lf 40599133 40599133) (.lf 39473638 52028657)) (.spT (.lf 40588267 40588267) (.lf 39492922 52009373))) (.spC (.spT (.lf 40578282 40578282) (.lf 39512215 51990071)) (.spT (.lf 40569157 40569157) (.lf 39512215 51970778))))) (.spC (.spC (.spC (.spT (.lf 40560870 40560870) (.lf 39531470 51951456)) (.spT (.lf 40553397 40553397) (.lf 39550782 51951456))) (.spC (.spT (.lf 40546720 40546720) (.lf 39570094 51932135)) (.spT (.lf 40540818 40540818) (.lf 39589425 51912804)))) (.spC (.spC (.spT (.lf 40535670 40535670) (.lf 39608784 51912795)) (.spT (.lf 40531259 40531259) (.lf 39628124 51912795))) (.spC (.spT (.lf 40527567 40527567) (.lf 39570028 51854699)) (.spT (.lf 40524575 40524575) (.lf 39570028 51893304)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B5_sub_42_p0 c4_B5_sub_42_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B5_sub_42_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B5_sub_42_p3 c4_B5_sub_42_p4))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B5_sub_42_p5 c4_B5_sub_42_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B5_sub_42_p7 c4_B5_sub_42_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B5_sub_42_p9 c4_B5_sub_42_p10) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B5_sub_42_p11 c4_B5_sub_42_p12))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11042283 11042283) (.lf 10665847 13970608)) (.spT (.lf 11027342 11027342) (.lf 10655411 13954953))) (.lf 13280583 17410162)) (.spT (.spC (.spT (.lf 11012462 11012462) (.lf 10645228 13937823)) (.spT (.lf 10997644 10997644) (.lf 10629664 13917072))) (.lf 13267639 17384274))) (.lf 23757049 31179578)) (.spT (.spC (.spT (.spC (.spT (.lf 10982886 10982886) (.lf 10623082 13899765)) (.spT (.lf 10968187 10968187) (.lf 10612718 13884219))) (.lf 13252955 17352766)) (.spT (.spC (.spT (.lf 10953549 10953549) (.lf 10602475 13867900)) (.spT (.lf 10938970 10938970) (.lf 10586959 13852384))) (.lf 13227246 17314203))) (.lf 23794607 31187563))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10924450 10924450) (.lf 10586684 13832493)) (.spT (.lf 10909989 10909989) (.lf 10566128 13822215))) (.lf 13207861 17279161)) (.spT (.spC (.spT (.lf 10895586 10895586) (.lf 10555859 13799903)) (.spT (.lf 10881241 10881241) (.lf 10545591 13789635))) (.lf 13195025 17253490))) (.lf 23759734 31132189)) (.spT (.spC (.spT (.spC (.spT (.lf 10866953 10866953) (.lf 10540412 13773828)) (.spT (.lf 10852723 10852723) (.lf 10519905 13753321))) (.lf 13175716 17222361)) (.spT (.spC (.spT (.lf 10838550 10838550) (.lf 10519915 13741305)) (.spT (.lf 10824434 10824434) (.lf 10504550 13720819))) (.lf 13162899 17196727))) (.lf 23724964 31067932)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10810373 10810373) (.lf 10494259 13709049)) (.spT (.lf 10796369 10796369) (.lf 10473802 13683478))) (.lf 13143595 17174745)) (.spT (.spC (.spT (.lf 10782420 10782420) (.lf 10468713 13680388)) (.spT (.lf 10768527 10768527) (.lf 10453408 13665083))) (.lf 13111600 17142750))) (.lf 23762177 31084817)) (.spT (.spC (.spT (.spC (.spT (.lf 10754689 10754689) (.lf 10443167 13651839)) (.spT (.lf 10740905 10740905) (.lf 10432979 13641650))) (.lf 13092365 17119310)) (.spT (.spC (.spT (.lf 10727175 10727175) (.lf 10417726 13622507)) (.spT (.lf 10713500 10713500) (.lf 10397378 13597073))) (.lf 13073224 17100169))) (.lf 23692629 31001429))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10699878 10699878) (.lf 10397438 13602359)) (.spT (.lf 10686310 10686310) (.lf 10372066 13566838))) (.lf 13041397 17061406)) (.spT (.spC (.spT (.lf 10672795 10672795) (.lf 10372036 13572978)) (.spT (.lf 10659333 10659333) (.lf 10361917 13562858))) (.lf 13003190 17016831))) (.lf 23646490 30961066)) (.spT (.spC (.spT (.spC (.spT (.lf 10645923 10645923) (.lf 10341361 13535784)) (.spT (.lf 10632565 10632565) (.lf 10331292 13530749))) (.lf 13003227 17025456)) (.spT (.spC (.spT (.lf 10619259 10619259) (.lf 10321104 13515294)) (.spT (.lf 10606005 10606005) (.lf 10301025 13490194))) (.lf 12965132 16974662))) (.lf 23577281 30949531))))) = true) ∧
    (evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 40230087 55581368) (.lf 40230087 55581368)) (.spC (.lf 40034225 54993782) (.lf 40034225 54993782))) (.spC (.spC (.lf 39800712 54488191) (.lf 39800712 54488191)) (.spC (.lf 39645544 54061478) (.spC (.lf 39606827 53945329) (.lf 39606827 53945329))))) (.spC (.spC (.spC (.spC (.lf 39569312 53755199) (.lf 39569312 53755199)) (.spC (.lf 39530671 53600631) (.lf 39530671 53600631))) (.spC (.spC (.lf 39472877 53427213) (.lf 39472877 53427213)) (.spC (.lf 39434348 53273098) (.lf 39434348 53273098)))) (.spC (.spC (.spC (.lf 39415159 53138547) (.lf 39415159 53138547)) (.spC (.lf 39376705 53003958) (.lf 39376705 53003958))) (.spC (.spC (.spT (.lf 41202470 41202470) (.lf 39357478 52907815)) (.spT (.lf 41160696 41160696) (.lf 39357478 52850162))) (.spC (.spT (.lf 41120716 41120716) (.lf 39357459 52811652)) (.spT (.lf 41082474 41082474) (.lf 39357459 52754027))))))) (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41045913 41045913) (.lf 39339141 52701436)) (.spT (.lf 41010980 41010980) (.lf 39339141 52643810))) (.spC (.spT (.lf 40977624 40977624) (.lf 39339141 52605393)) (.spT (.lf 40945795 40945795) (.lf 39339141 52547767)))) (.spC (.spC (.spT (.lf 40915447 40915447) (.lf 39339141 52509350)) (.spT (.lf 40886534 40886534) (.lf 39339141 52470933))) (.spC (.spT (.lf 40859012 40859012) (.lf 39339131 52432525)) (.spT (.lf 40832841 40832841) (.lf 39358349 52394089))))) (.spC (.spC (.spC (.spT (.lf 40807980 40807980) (.lf 39358349 52355625)) (.spT (.lf 40784390 40784390) (.lf 39358349 52317189))) (.spC (.spT (.lf 40762035 40762035) (.lf 39377567 52297981)) (.spT (.lf 40740878 40740878) (.lf 39377567 52259526)))) (.spC (.spC (.spT (.lf 40720885 40720885) (.lf 39377567 52221081)) (.spT (.lf 40702024 40702024) (.lf 39396804 52201844))) (.spC (.spT (.lf 40684262 40684262) (.lf 39396794 52163371)) (.spT (.lf 40667569 40667569) (.lf 39416040 52144125)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40651914 40651914) (.lf 39415862 52124972)) (.spT (.lf 40637271 40637271) (.lf 39435118 52086461))) (.spC (.spT (.lf 40623610 40623610) (.lf 39454373 52067206)) (.spT (.lf 40610906 40610906) (.lf 39454373 52047941)))) (.spC (.spC (.spT (.lf 40599133 40599133) (.lf 39473638 52028657)) (.spT (.lf 40588267 40588267) (.lf 39492922 52009373))) (.spC (.spT (.lf 40578282 40578282) (.lf 39512215 51990071)) (.spT (.lf 40569157 40569157) (.lf 39512215 51970778))))) (.spC (.spC (.spC (.spT (.lf 40560870 40560870) (.lf 39531470 51951456)) (.spT (.lf 40553397 40553397) (.lf 39550782 51951456))) (.spC (.spT (.lf 40546720 40546720) (.lf 39570094 51932135)) (.spT (.lf 40540818 40540818) (.lf 39589425 51912804)))) (.spC (.spC (.spT (.lf 40535670 40535670) (.lf 39608784 51912795)) (.spT (.lf 40531259 40531259) (.lf 39628124 51912795))) (.spC (.spT (.lf 40527567 40527567) (.lf 39570028 51854699)) (.spT (.lf 40524575 40524575) (.lf 39570028 51893304)))))))) = true) :=
  ⟨c4_B5_sub_41, c4_B5_sub_42⟩
