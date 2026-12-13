-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:30:00.741914+00:00
-- url     : https://prove2.me/submissions/ac4a9426-22f0-4bbd-b1c1-5c9035d5efd7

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

private theorem c4_B0a_sub_24_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208715763713780942587679473664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9709466 9709466) (.lf 10774456 10811443)) (.spT (.lf 9691914 9691914) (.lf 10758697 10795683))) (.lf 15120619 15120619)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_24_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208715763713780942587679473664, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9674443 9674443) (.lf 10742937 10779954)) (.spT (.lf 9657052 9657052) (.lf 10721985 10759002))) (.lf 15088385 15088385)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_24_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19456570 19456570) (.lf 21568643 21672943)) (.spT (.lf 19426503 19426503) (.lf 21537079 21651901))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_24_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9639740 9639740) (.lf 10708021 10743102)) (.spT (.lf 9622507 9622507) (.lf 10692343 10727424))) (.lf 15056465 15056465)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_24_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9605352 9605352) (.lf 10671478 10706584)) (.spT (.lf 9588275 9588275) (.lf 10655838 10690944))) (.lf 15024855 15024855)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_24_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19396746 19396746) (.lf 21507648 21622335)) (.spT (.lf 19367297 19367297) (.lf 21486645 21590830))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_24_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9571275 9571275) (.lf 10636753 10674034)) (.spT (.lf 9554352 9554352) (.lf 10626356 10663636))) (.lf 14993551 14993551)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_24_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9537505 9537505) (.lf 10606598 10643928)) (.spT (.lf 9520734 9520734) (.lf 10591076 10628406))) (.lf 14962549 14962549)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_24_p8 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19338149 19338149) (.lf 21457220 21571751)) (.spT (.lf 19309300 19309300) (.lf 21436266 21540320))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_24_p9 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9504038 9504038) (.lf 10575270 10610794)) (.spT (.lf 9487416 9487416) (.lf 10554626 10590149))) (.lf 14931844 14931844)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_24_p10 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9470869 9470869) (.lf 10540127 10575700)) (.spT (.lf 9454395 9454395) (.lf 10524717 10560290))) (.lf 14901432 14901432)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_24_p11 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19280745 19280745) (.lf 21394429 21508810)) (.spT (.lf 19252480 19252480) (.lf 21373546 21487927))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_24 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9709466 9709466) (.lf 10774456 10811443)) (.spT (.lf 9691914 9691914) (.lf 10758697 10795683))) (.lf 15120619 15120619)) (.spT (.spC (.spT (.lf 9674443 9674443) (.lf 10742937 10779954)) (.spT (.lf 9657052 9657052) (.lf 10721985 10759002))) (.lf 15088385 15088385))) (.spC (.spT (.lf 19456570 19456570) (.lf 21568643 21672943)) (.spT (.lf 19426503 19426503) (.lf 21537079 21651901)))) (.spT (.spC (.spT (.spC (.spT (.lf 9639740 9639740) (.lf 10708021 10743102)) (.spT (.lf 9622507 9622507) (.lf 10692343 10727424))) (.lf 15056465 15056465)) (.spT (.spC (.spT (.lf 9605352 9605352) (.lf 10671478 10706584)) (.spT (.lf 9588275 9588275) (.lf 10655838 10690944))) (.lf 15024855 15024855))) (.spC (.spT (.lf 19396746 19396746) (.lf 21507648 21622335)) (.spT (.lf 19367297 19367297) (.lf 21486645 21590830))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9571275 9571275) (.lf 10636753 10674034)) (.spT (.lf 9554352 9554352) (.lf 10626356 10663636))) (.lf 14993551 14993551)) (.spT (.spC (.spT (.lf 9537505 9537505) (.lf 10606598 10643928)) (.spT (.lf 9520734 9520734) (.lf 10591076 10628406))) (.lf 14962549 14962549))) (.spC (.spT (.lf 19338149 19338149) (.lf 21457220 21571751)) (.spT (.lf 19309300 19309300) (.lf 21436266 21540320)))) (.spT (.spC (.spT (.spC (.spT (.lf 9504038 9504038) (.lf 10575270 10610794)) (.spT (.lf 9487416 9487416) (.lf 10554626 10590149))) (.lf 14931844 14931844)) (.spT (.spC (.spT (.lf 9470869 9470869) (.lf 10540127 10575700)) (.spT (.lf 9454395 9454395) (.lf 10524717 10560290))) (.lf 14901432 14901432))) (.spC (.spT (.lf 19280745 19280745) (.lf 21394429 21508810)) (.spT (.lf 19252480 19252480) (.lf 21373546 21487927)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208715763713780942587679473664, 0, true⟩) (by decide +kernel) c4_B0a_sub_24_p0 c4_B0a_sub_24_p1) c4_B0a_sub_24_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩) (by decide +kernel) c4_B0a_sub_24_p3 c4_B0a_sub_24_p4) c4_B0a_sub_24_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩) (by decide +kernel) c4_B0a_sub_24_p6 c4_B0a_sub_24_p7) c4_B0a_sub_24_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩) (by decide +kernel) c4_B0a_sub_24_p9 c4_B0a_sub_24_p10) c4_B0a_sub_24_p11)))

private theorem c4_B0a_sub_25_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9437994 9437994) (.lf 10510513 10546553)) (.spT (.lf 9421666 9421666) (.lf 10490015 10526055))) (.lf 14871310 14871310)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_25_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9405410 9405410) (.lf 10474679 10510744)) (.spT (.lf 9389226 9389226) (.lf 10459343 10495407))) (.lf 14841473 14841473)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_25_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19224500 19224500) (.lf 21344731 21461308)) (.spT (.lf 19196803 19196803) (.lf 21313510 21430087))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_25_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9373113 9373113) (.lf 10445619 10483727)) (.spT (.lf 9357071 9357071) (.lf 10425227 10463335))) (.lf 14811917 14811917)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_25_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9341099 9341099) (.lf 10410799 10448956)) (.spT (.lf 9325196 9325196) (.lf 10395578 10433735))) (.lf 14782640 14782640)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_25_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19169384 19169384) (.lf 21282289 21398710)) (.spT (.lf 19142240 19142240) (.lf 21261546 21377967))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_25_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9309364 9309364) (.lf 10381886 10418284)) (.spT (.lf 9293600 9293600) (.lf 10366700 10403098))) (.lf 14753636 14753636)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_25_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9277904 9277904) (.lf 10351527 10387949)) (.spT (.lf 9262276 9262276) (.lf 10336378 10372801))) (.lf 14724903 14724903)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_25_p8 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19115367 19115367) (.lf 21244606 21350440)) (.spT (.lf 19088760 19088760) (.lf 21213502 21329703))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_25_p9 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9246716 9246716) (.lf 10321993 10356155)) (.spT (.lf 9231223 9231223) (.lf 10306910 10341072))) (.lf 14696437 14696437)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_25_p10 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9215797 9215797) (.lf 10291753 10327031)) (.spT (.lf 9200437 9200437) (.lf 10276713 10311992))) (.lf 14668235 14668235)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_25_p11 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19062418 19062418) (.lf 21192795 21298527)) (.spT (.lf 19036335 19036335) (.lf 21172119 21277851))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_25 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9437994 9437994) (.lf 10510513 10546553)) (.spT (.lf 9421666 9421666) (.lf 10490015 10526055))) (.lf 14871310 14871310)) (.spT (.spC (.spT (.lf 9405410 9405410) (.lf 10474679 10510744)) (.spT (.lf 9389226 9389226) (.lf 10459343 10495407))) (.lf 14841473 14841473))) (.spC (.spT (.lf 19224500 19224500) (.lf 21344731 21461308)) (.spT (.lf 19196803 19196803) (.lf 21313510 21430087)))) (.spT (.spC (.spT (.spC (.spT (.lf 9373113 9373113) (.lf 10445619 10483727)) (.spT (.lf 9357071 9357071) (.lf 10425227 10463335))) (.lf 14811917 14811917)) (.spT (.spC (.spT (.lf 9341099 9341099) (.lf 10410799 10448956)) (.spT (.lf 9325196 9325196) (.lf 10395578 10433735))) (.lf 14782640 14782640))) (.spC (.spT (.lf 19169384 19169384) (.lf 21282289 21398710)) (.spT (.lf 19142240 19142240) (.lf 21261546 21377967))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9309364 9309364) (.lf 10381886 10418284)) (.spT (.lf 9293600 9293600) (.lf 10366700 10403098))) (.lf 14753636 14753636)) (.spT (.spC (.spT (.lf 9277904 9277904) (.lf 10351527 10387949)) (.spT (.lf 9262276 9262276) (.lf 10336378 10372801))) (.lf 14724903 14724903))) (.spC (.spT (.lf 19115367 19115367) (.lf 21244606 21350440)) (.spT (.lf 19088760 19088760) (.lf 21213502 21329703)))) (.spT (.spC (.spT (.spC (.spT (.lf 9246716 9246716) (.lf 10321993 10356155)) (.spT (.lf 9231223 9231223) (.lf 10306910 10341072))) (.lf 14696437 14696437)) (.spT (.spC (.spT (.lf 9215797 9215797) (.lf 10291753 10327031)) (.spT (.lf 9200437 9200437) (.lf 10276713 10311992))) (.lf 14668235 14668235))) (.spC (.spT (.lf 19062418 19062418) (.lf 21192795 21298527)) (.spT (.lf 19036335 19036335) (.lf 21172119 21277851)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208759285043287069237968896000, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208754449340008610721270071296, 0, true⟩) (by decide +kernel) c4_B0a_sub_25_p0 c4_B0a_sub_25_p1) c4_B0a_sub_25_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208764120746565527754667720704, 0, true⟩) (by decide +kernel) c4_B0a_sub_25_p3 c4_B0a_sub_25_p4) c4_B0a_sub_25_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208773792153122444788065370112, 0, true⟩) (by decide +kernel) c4_B0a_sub_25_p6 c4_B0a_sub_25_p7) c4_B0a_sub_25_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208783463559679361821463019520, 0, true⟩) (by decide +kernel) c4_B0a_sub_25_p9 c4_B0a_sub_25_p10) c4_B0a_sub_25_p11)))

private theorem c4_B0a_sub_26_p0 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9185143 9185143) (.lf 10257543 10294308)) (.spT (.lf 9169914 9169914) (.lf 10242532 10279297))) (.lf 14640292 14640292)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_26_p1 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9154750 9154750) (.lf 10227606 10264395)) (.spT (.lf 9139650 9139650) (.lf 10212631 10249421))) (.lf 14612606 14612606)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_26_p2 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19010510 19010510) (.lf 21140987 21246567)) (.spT (.lf 18984937 18984937) (.lf 21120381 21225962))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_26_p3 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9124615 9124615) (.lf 10202665 10237387)) (.spT (.lf 9109644 9109644) (.lf 10182738 10217460))) (.lf 14585173 14585173)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_26_p4 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9094735 9094735) (.lf 10172833 10208649)) (.spT (.lf 9079890 9079890) (.lf 10152964 10193747))) (.lf 14557990 14557990)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_26_p5 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18959615 18959615) (.lf 21089448 21197043)) (.spT (.lf 18934539 18934539) (.lf 21068893 21176488))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_26_p6 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9065107 9065107) (.lf 10143068 10179642)) (.spT (.lf 9050386 9050386) (.lf 10128196 10164769))) (.lf 14531054 14531054)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_26_p7 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9035727 9035727) (.lf 10114087 10150708)) (.spT (.lf 9021130 9021130) (.lf 10099286 10135907))) (.lf 14504362 14504362)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_26_p8 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18909707 18909707) (.lf 21051929 21155010)) (.spT (.lf 18885115 18885115) (.lf 21021122 21134471))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_26_p9 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9006593 9006593) (.lf 10082388 10119553)) (.spT (.lf 8992117 8992117) (.lf 10067619 10104784))) (.lf 14477910 14477910)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_26_p10 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8977701 8977701) (.lf 10053537 10090745)) (.spT (.lf 8963344 8963344) (.lf 10038832 10076040))) (.lf 14451696 14451696)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_26_p11 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18860760 18860760) (.lf 21000553 21105671)) (.spT (.lf 18836640 18836640) (.lf 20980075 21085193))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_26 :
    evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9185143 9185143) (.lf 10257543 10294308)) (.spT (.lf 9169914 9169914) (.lf 10242532 10279297))) (.lf 14640292 14640292)) (.spT (.spC (.spT (.lf 9154750 9154750) (.lf 10227606 10264395)) (.spT (.lf 9139650 9139650) (.lf 10212631 10249421))) (.lf 14612606 14612606))) (.spC (.spT (.lf 19010510 19010510) (.lf 21140987 21246567)) (.spT (.lf 18984937 18984937) (.lf 21120381 21225962)))) (.spT (.spC (.spT (.spC (.spT (.lf 9124615 9124615) (.lf 10202665 10237387)) (.spT (.lf 9109644 9109644) (.lf 10182738 10217460))) (.lf 14585173 14585173)) (.spT (.spC (.spT (.lf 9094735 9094735) (.lf 10172833 10208649)) (.spT (.lf 9079890 9079890) (.lf 10152964 10193747))) (.lf 14557990 14557990))) (.spC (.spT (.lf 18959615 18959615) (.lf 21089448 21197043)) (.spT (.lf 18934539 18934539) (.lf 21068893 21176488))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9065107 9065107) (.lf 10143068 10179642)) (.spT (.lf 9050386 9050386) (.lf 10128196 10164769))) (.lf 14531054 14531054)) (.spT (.spC (.spT (.lf 9035727 9035727) (.lf 10114087 10150708)) (.spT (.lf 9021130 9021130) (.lf 10099286 10135907))) (.lf 14504362 14504362))) (.spC (.spT (.lf 18909707 18909707) (.lf 21051929 21155010)) (.spT (.lf 18885115 18885115) (.lf 21021122 21134471)))) (.spT (.spC (.spT (.spC (.spT (.lf 9006593 9006593) (.lf 10082388 10119553)) (.spT (.lf 8992117 8992117) (.lf 10067619 10104784))) (.lf 14477910 14477910)) (.spT (.spC (.spT (.lf 8977701 8977701) (.lf 10053537 10090745)) (.spT (.lf 8963344 8963344) (.lf 10038832 10076040))) (.lf 14451696 14451696))) (.spC (.spT (.lf 18860760 18860760) (.lf 21000553 21105671)) (.spT (.lf 18836640 18836640) (.lf 20980075 21085193)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208793134966236278854860668928, 0, true⟩) (by decide +kernel) c4_B0a_sub_26_p0 c4_B0a_sub_26_p1) c4_B0a_sub_26_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208802806372793195888258318336, 0, true⟩) (by decide +kernel) c4_B0a_sub_26_p3 c4_B0a_sub_26_p4) c4_B0a_sub_26_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208812477779350112921655967744, 0, true⟩) (by decide +kernel) c4_B0a_sub_26_p6 c4_B0a_sub_26_p7) c4_B0a_sub_26_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208822149185907029955053617152, 0, true⟩) (by decide +kernel) c4_B0a_sub_26_p9 c4_B0a_sub_26_p10) c4_B0a_sub_26_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9709466 9709466) (.lf 10774456 10811443)) (.spT (.lf 9691914 9691914) (.lf 10758697 10795683))) (.lf 15120619 15120619)) (.spT (.spC (.spT (.lf 9674443 9674443) (.lf 10742937 10779954)) (.spT (.lf 9657052 9657052) (.lf 10721985 10759002))) (.lf 15088385 15088385))) (.spC (.spT (.lf 19456570 19456570) (.lf 21568643 21672943)) (.spT (.lf 19426503 19426503) (.lf 21537079 21651901)))) (.spT (.spC (.spT (.spC (.spT (.lf 9639740 9639740) (.lf 10708021 10743102)) (.spT (.lf 9622507 9622507) (.lf 10692343 10727424))) (.lf 15056465 15056465)) (.spT (.spC (.spT (.lf 9605352 9605352) (.lf 10671478 10706584)) (.spT (.lf 9588275 9588275) (.lf 10655838 10690944))) (.lf 15024855 15024855))) (.spC (.spT (.lf 19396746 19396746) (.lf 21507648 21622335)) (.spT (.lf 19367297 19367297) (.lf 21486645 21590830))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9571275 9571275) (.lf 10636753 10674034)) (.spT (.lf 9554352 9554352) (.lf 10626356 10663636))) (.lf 14993551 14993551)) (.spT (.spC (.spT (.lf 9537505 9537505) (.lf 10606598 10643928)) (.spT (.lf 9520734 9520734) (.lf 10591076 10628406))) (.lf 14962549 14962549))) (.spC (.spT (.lf 19338149 19338149) (.lf 21457220 21571751)) (.spT (.lf 19309300 19309300) (.lf 21436266 21540320)))) (.spT (.spC (.spT (.spC (.spT (.lf 9504038 9504038) (.lf 10575270 10610794)) (.spT (.lf 9487416 9487416) (.lf 10554626 10590149))) (.lf 14931844 14931844)) (.spT (.spC (.spT (.lf 9470869 9470869) (.lf 10540127 10575700)) (.spT (.lf 9454395 9454395) (.lf 10524717 10560290))) (.lf 14901432 14901432))) (.spC (.spT (.lf 19280745 19280745) (.lf 21394429 21508810)) (.spT (.lf 19252480 19252480) (.lf 21373546 21487927)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9437994 9437994) (.lf 10510513 10546553)) (.spT (.lf 9421666 9421666) (.lf 10490015 10526055))) (.lf 14871310 14871310)) (.spT (.spC (.spT (.lf 9405410 9405410) (.lf 10474679 10510744)) (.spT (.lf 9389226 9389226) (.lf 10459343 10495407))) (.lf 14841473 14841473))) (.spC (.spT (.lf 19224500 19224500) (.lf 21344731 21461308)) (.spT (.lf 19196803 19196803) (.lf 21313510 21430087)))) (.spT (.spC (.spT (.spC (.spT (.lf 9373113 9373113) (.lf 10445619 10483727)) (.spT (.lf 9357071 9357071) (.lf 10425227 10463335))) (.lf 14811917 14811917)) (.spT (.spC (.spT (.lf 9341099 9341099) (.lf 10410799 10448956)) (.spT (.lf 9325196 9325196) (.lf 10395578 10433735))) (.lf 14782640 14782640))) (.spC (.spT (.lf 19169384 19169384) (.lf 21282289 21398710)) (.spT (.lf 19142240 19142240) (.lf 21261546 21377967))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9309364 9309364) (.lf 10381886 10418284)) (.spT (.lf 9293600 9293600) (.lf 10366700 10403098))) (.lf 14753636 14753636)) (.spT (.spC (.spT (.lf 9277904 9277904) (.lf 10351527 10387949)) (.spT (.lf 9262276 9262276) (.lf 10336378 10372801))) (.lf 14724903 14724903))) (.spC (.spT (.lf 19115367 19115367) (.lf 21244606 21350440)) (.spT (.lf 19088760 19088760) (.lf 21213502 21329703)))) (.spT (.spC (.spT (.spC (.spT (.lf 9246716 9246716) (.lf 10321993 10356155)) (.spT (.lf 9231223 9231223) (.lf 10306910 10341072))) (.lf 14696437 14696437)) (.spT (.spC (.spT (.lf 9215797 9215797) (.lf 10291753 10327031)) (.spT (.lf 9200437 9200437) (.lf 10276713 10311992))) (.lf 14668235 14668235))) (.spC (.spT (.lf 19062418 19062418) (.lf 21192795 21298527)) (.spT (.lf 19036335 19036335) (.lf 21172119 21277851)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9185143 9185143) (.lf 10257543 10294308)) (.spT (.lf 9169914 9169914) (.lf 10242532 10279297))) (.lf 14640292 14640292)) (.spT (.spC (.spT (.lf 9154750 9154750) (.lf 10227606 10264395)) (.spT (.lf 9139650 9139650) (.lf 10212631 10249421))) (.lf 14612606 14612606))) (.spC (.spT (.lf 19010510 19010510) (.lf 21140987 21246567)) (.spT (.lf 18984937 18984937) (.lf 21120381 21225962)))) (.spT (.spC (.spT (.spC (.spT (.lf 9124615 9124615) (.lf 10202665 10237387)) (.spT (.lf 9109644 9109644) (.lf 10182738 10217460))) (.lf 14585173 14585173)) (.spT (.spC (.spT (.lf 9094735 9094735) (.lf 10172833 10208649)) (.spT (.lf 9079890 9079890) (.lf 10152964 10193747))) (.lf 14557990 14557990))) (.spC (.spT (.lf 18959615 18959615) (.lf 21089448 21197043)) (.spT (.lf 18934539 18934539) (.lf 21068893 21176488))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9065107 9065107) (.lf 10143068 10179642)) (.spT (.lf 9050386 9050386) (.lf 10128196 10164769))) (.lf 14531054 14531054)) (.spT (.spC (.spT (.lf 9035727 9035727) (.lf 10114087 10150708)) (.spT (.lf 9021130 9021130) (.lf 10099286 10135907))) (.lf 14504362 14504362))) (.spC (.spT (.lf 18909707 18909707) (.lf 21051929 21155010)) (.spT (.lf 18885115 18885115) (.lf 21021122 21134471)))) (.spT (.spC (.spT (.spC (.spT (.lf 9006593 9006593) (.lf 10082388 10119553)) (.spT (.lf 8992117 8992117) (.lf 10067619 10104784))) (.lf 14477910 14477910)) (.spT (.spC (.spT (.lf 8977701 8977701) (.lf 10053537 10090745)) (.spT (.lf 8963344 8963344) (.lf 10038832 10076040))) (.lf 14451696 14451696))) (.spC (.spT (.lf 18860760 18860760) (.lf 21000553 21105671)) (.spT (.lf 18836640 18836640) (.lf 20980075 21085193)))))) = true) :=
  ⟨c4_B0a_sub_24, c4_B0a_sub_25, c4_B0a_sub_26⟩
