-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P03_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:57.723572+00:00
-- url     : https://prove2.me/submissions/f6c26fd4-0c0d-4f37-8804-d84fc081a2aa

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_68_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 347420456 406848686) (.lf 383360503 452522496)) (.spT (.lf 353575543 412454001) (.lf 390152323 458936992))) (.spC (.lf 527693664 642986928) (.lf 527693664 642986928))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_68_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 359153803 417986494) (.lf 396307644 464815815)) (.spT (.lf 364815341 423102392) (.lf 402554859 471063030))) (.spC (.lf 546052788 659911106) (.lf 546052788 659911106))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_68_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 370221549 428430935) (.lf 408520330 476703357)) (.spT (.lf 375692803 433754796) (.lf 414557576 482740603))) (.spC (.lf 563834080 677259187) (.lf 563834080 677259187))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_68_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 380826625 438672219) (.lf 420675798 488380981)) (.spT (.lf 385657759 443993421) (.lf 426472511 493970669))) (.lf 580039420 693665924)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_68 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 347420456 406848686) (.lf 383360503 452522496)) (.spT (.lf 353575543 412454001) (.lf 390152323 458936992))) (.spC (.lf 527693664 642986928) (.lf 527693664 642986928))) (.spT (.spC (.spT (.lf 359153803 417986494) (.lf 396307644 464815815)) (.spT (.lf 364815341 423102392) (.lf 402554859 471063030))) (.spC (.lf 546052788 659911106) (.lf 546052788 659911106)))) (.spC (.spT (.spC (.spT (.lf 370221549 428430935) (.lf 408520330 476703357)) (.spT (.lf 375692803 433754796) (.lf 414557576 482740603))) (.spC (.lf 563834080 677259187) (.lf 563834080 677259187))) (.spT (.spC (.spT (.lf 380826625 438672219) (.lf 420675798 488380981)) (.spT (.lf 385657759 443993421) (.lf 426472511 493970669))) (.lf 580039420 693665924)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B1b_sub_68_p0 c4_B1b_sub_68_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B1b_sub_68_p2 c4_B1b_sub_68_p3))

private theorem c4_B1b_sub_69_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 664751160 836439171) (.lf 733518522 933859600)) (.spT (.lf 690224993 859441534) (.lf 758358790 960161061))) (.spC (.lf 1008946563 1364227644) (.lf 1008946563 1364227644))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_69_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 710143988 880833420) (.lf 783607160 984906246)) (.spT (.lf 731321245 901116119) (.lf 806975166 1006716385))) (.spC (.lf 1075700098 1429112759) (.lf 1075700098 1429112759))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_69 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 664751160 836439171) (.lf 733518522 933859600)) (.spT (.lf 690224993 859441534) (.lf 758358790 960161061))) (.spC (.lf 1008946563 1364227644) (.lf 1008946563 1364227644))) (.spT (.spC (.spT (.lf 710143988 880833420) (.lf 783607160 984906246)) (.spT (.lf 731321245 901116119) (.lf 806975166 1006716385))) (.spC (.lf 1075700098 1429112759) (.lf 1075700098 1429112759)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B1b_sub_69_p0 c4_B1b_sub_69_p1)

private theorem c4_B1b_sub_70_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.spC (.lf 1254857300 1799375143) (.lf 1254857300 1799375143)) (.lf 1490813373 2271287290)) (.spT (.lf 1334631276 1881670803) (.lf 1460109430 2121220006))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_70_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1708655724 2780644238) (.lf 1818776987 3054171246)) (.spT (.lf 1811914916 2872989740) (.lf 1924689703 3143649230))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_70 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1254857300 1799375143) (.lf 1254857300 1799375143)) (.lf 1490813373 2271287290)) (.spT (.lf 1334631276 1881670803) (.lf 1460109430 2121220006))) (.spC (.spT (.lf 1708655724 2780644238) (.lf 1818776987 3054171246)) (.spT (.lf 1811914916 2872989740) (.lf 1924689703 3143649230)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B1b_sub_70_p0 c4_B1b_sub_70_p1)

theorem c4_B1b_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B1b_sub_72_p0 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16432462 17713318) (.lf 22841107 22841107)) (.spT (.lf 16400445 17681740) (.lf 22787967 22787967))) (.spC (.spT (.lf 28517512 28517512) (.lf 30116188 32509172)) (.spT (.lf 28458125 28458125) (.lf 30057511 32450495)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p1 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spT (.spC (.lf 16387121 17727632) (.lf 16387121 17727632)) (.lf 22709030 22709030)) (.spT (.lf 28369931 28369931) (.lf 29896576 32322950))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p2 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16256842 17533509) (.lf 22605200 22605200)) (.spT (.lf 16177772 17455522) (.lf 22502960 22502960))) (.spC (.spT (.lf 28253967 28253967) (.lf 29831669 32213521)) (.spT (.lf 28139824 28139824) (.lf 29715366 32097219)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p3 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 16099315 17381753) (.lf 16099315 17381753)) (.lf 22402274 22402274)) (.spT (.spC (.lf 16013013 17287462) (.lf 16013013 17287462)) (.lf 22303109 22303109))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p4 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28027463 28027463) (.lf 29600191 31978809)) (.spT (.lf 27916845 27916845) (.lf 29484790 31863409))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p5 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15940222 17207893) (.lf 15940222 17207893)) (.lf 22205432 22205432)) (.spT (.spC (.lf 15839580 17099580) (.lf 15839580 17099580)) (.lf 22109210 22109210))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p6 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27807930 27807930) (.lf 29355561 31718771)) (.spT (.lf 27700684 27700684) (.lf 29255420 31618631))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p7 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15793094 17064448) (.lf 15793094 17064448)) (.lf 22014413 22014413)) (.spT (.spC (.lf 15685762 16940663) (.lf 15685762 16940663)) (.lf 21921010 21921010))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p8 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27595069 27595069) (.lf 29149154 31510674)) (.spT (.lf 27491052 27491052) (.lf 29049669 31411189))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p9 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15632200 16887793) (.lf 15601669 16857261)) (.lf 21828971 21828971)) (.spT (.spC (.lf 15563672 16820203) (.lf 15518075 16767007)) (.lf 21738269 21738269))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p10 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27388599 27388599) (.lf 28950571 31309031)) (.spT (.lf 27287676 27287676) (.lf 28823533 31196108))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p11 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14743769 14743769) (.lf 15480192 16730279)) (.spT (.lf 14705605 14705605) (.lf 15434840 16684927))) (.lf 21648875 21648875)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p12 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 15356914 16607725) (.spT (.lf 14630056 14630056) (.lf 15356914 16600226))) (.lf 21560763 21560763)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p13 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27188253 27188253) (.lf 28738985 31096065)) (.spT (.lf 27090297 27090297) (.lf 28641043 30998123))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p14 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 15279201 16533981) (.spT (.lf 14555528 14555528) (.lf 15279201 16519060))) (.lf 21473907 21473907)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p15 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14518641 14518641) (.lf 15256950 16503931)) (.spT (.lf 14482002 14482002) (.lf 15219810 16459364))) (.lf 21388280 21388280)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_72_p16 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26993779 26993779) (.lf 28543197 30897168)) (.spT (.lf 26898670 26898670) (.lf 28418129 30758204))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_72 :
    evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16432462 17713318) (.lf 22841107 22841107)) (.spT (.lf 16400445 17681740) (.lf 22787967 22787967))) (.spC (.spT (.lf 28517512 28517512) (.lf 30116188 32509172)) (.spT (.lf 28458125 28458125) (.lf 30057511 32450495)))) (.spT (.spT (.spC (.lf 16387121 17727632) (.lf 16387121 17727632)) (.lf 22709030 22709030)) (.spT (.lf 28369931 28369931) (.lf 29896576 32322950)))) (.spT (.spC (.spT (.lf 16256842 17533509) (.lf 22605200 22605200)) (.spT (.lf 16177772 17455522) (.lf 22502960 22502960))) (.spC (.spT (.lf 28253967 28253967) (.lf 29831669 32213521)) (.spT (.lf 28139824 28139824) (.lf 29715366 32097219))))) (.spC (.spT (.spC (.spT (.spC (.lf 16099315 17381753) (.lf 16099315 17381753)) (.lf 22402274 22402274)) (.spT (.spC (.lf 16013013 17287462) (.lf 16013013 17287462)) (.lf 22303109 22303109))) (.spC (.spT (.lf 28027463 28027463) (.lf 29600191 31978809)) (.spT (.lf 27916845 27916845) (.lf 29484790 31863409)))) (.spT (.spC (.spT (.spC (.lf 15940222 17207893) (.lf 15940222 17207893)) (.lf 22205432 22205432)) (.spT (.spC (.lf 15839580 17099580) (.lf 15839580 17099580)) (.lf 22109210 22109210))) (.spC (.spT (.lf 27807930 27807930) (.lf 29355561 31718771)) (.spT (.lf 27700684 27700684) (.lf 29255420 31618631)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 15793094 17064448) (.lf 15793094 17064448)) (.lf 22014413 22014413)) (.spT (.spC (.lf 15685762 16940663) (.lf 15685762 16940663)) (.lf 21921010 21921010))) (.spC (.spT (.lf 27595069 27595069) (.lf 29149154 31510674)) (.spT (.lf 27491052 27491052) (.lf 29049669 31411189)))) (.spT (.spC (.spT (.spC (.lf 15632200 16887793) (.lf 15601669 16857261)) (.lf 21828971 21828971)) (.spT (.spC (.lf 15563672 16820203) (.lf 15518075 16767007)) (.lf 21738269 21738269))) (.spC (.spT (.lf 27388599 27388599) (.lf 28950571 31309031)) (.spT (.lf 27287676 27287676) (.lf 28823533 31196108))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14743769 14743769) (.lf 15480192 16730279)) (.spT (.lf 14705605 14705605) (.lf 15434840 16684927))) (.lf 21648875 21648875)) (.spT (.spC (.lf 15356914 16607725) (.spT (.lf 14630056 14630056) (.lf 15356914 16600226))) (.lf 21560763 21560763))) (.spC (.spT (.lf 27188253 27188253) (.lf 28738985 31096065)) (.spT (.lf 27090297 27090297) (.lf 28641043 30998123)))) (.spT (.spC (.spT (.spC (.lf 15279201 16533981) (.spT (.lf 14555528 14555528) (.lf 15279201 16519060))) (.lf 21473907 21473907)) (.spT (.spC (.spT (.lf 14518641 14518641) (.lf 15256950 16503931)) (.spT (.lf 14482002 14482002) (.lf 15219810 16459364))) (.lf 21388280 21388280))) (.spC (.spT (.lf 26993779 26993779) (.lf 28543197 30897168)) (.spT (.lf 26898670 26898670) (.lf 28418129 30758204))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩) (by decide +kernel) c4_B1b_sub_72_p0 c4_B1b_sub_72_p1) c4_B1b_sub_72_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1b_sub_72_p3 c4_B1b_sub_72_p4) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1b_sub_72_p5 c4_B1b_sub_72_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1b_sub_72_p7 c4_B1b_sub_72_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1b_sub_72_p9 c4_B1b_sub_72_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩) (by decide +kernel) c4_B1b_sub_72_p11 c4_B1b_sub_72_p12) c4_B1b_sub_72_p13) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩) (by decide +kernel) c4_B1b_sub_72_p14 c4_B1b_sub_72_p15) c4_B1b_sub_72_p16))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 347420456 406848686) (.lf 383360503 452522496)) (.spT (.lf 353575543 412454001) (.lf 390152323 458936992))) (.spC (.lf 527693664 642986928) (.lf 527693664 642986928))) (.spT (.spC (.spT (.lf 359153803 417986494) (.lf 396307644 464815815)) (.spT (.lf 364815341 423102392) (.lf 402554859 471063030))) (.spC (.lf 546052788 659911106) (.lf 546052788 659911106)))) (.spC (.spT (.spC (.spT (.lf 370221549 428430935) (.lf 408520330 476703357)) (.spT (.lf 375692803 433754796) (.lf 414557576 482740603))) (.spC (.lf 563834080 677259187) (.lf 563834080 677259187))) (.spT (.spC (.spT (.lf 380826625 438672219) (.lf 420675798 488380981)) (.spT (.lf 385657759 443993421) (.lf 426472511 493970669))) (.lf 580039420 693665924)))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 664751160 836439171) (.lf 733518522 933859600)) (.spT (.lf 690224993 859441534) (.lf 758358790 960161061))) (.spC (.lf 1008946563 1364227644) (.lf 1008946563 1364227644))) (.spT (.spC (.spT (.lf 710143988 880833420) (.lf 783607160 984906246)) (.spT (.lf 731321245 901116119) (.lf 806975166 1006716385))) (.spC (.lf 1075700098 1429112759) (.lf 1075700098 1429112759)))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 1254857300 1799375143) (.lf 1254857300 1799375143)) (.lf 1490813373 2271287290)) (.spT (.lf 1334631276 1881670803) (.lf 1460109430 2121220006))) (.spC (.spT (.lf 1708655724 2780644238) (.lf 1818776987 3054171246)) (.spT (.lf 1811914916 2872989740) (.lf 1924689703 3143649230)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B1b_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16432462 17713318) (.lf 22841107 22841107)) (.spT (.lf 16400445 17681740) (.lf 22787967 22787967))) (.spC (.spT (.lf 28517512 28517512) (.lf 30116188 32509172)) (.spT (.lf 28458125 28458125) (.lf 30057511 32450495)))) (.spT (.spT (.spC (.lf 16387121 17727632) (.lf 16387121 17727632)) (.lf 22709030 22709030)) (.spT (.lf 28369931 28369931) (.lf 29896576 32322950)))) (.spT (.spC (.spT (.lf 16256842 17533509) (.lf 22605200 22605200)) (.spT (.lf 16177772 17455522) (.lf 22502960 22502960))) (.spC (.spT (.lf 28253967 28253967) (.lf 29831669 32213521)) (.spT (.lf 28139824 28139824) (.lf 29715366 32097219))))) (.spC (.spT (.spC (.spT (.spC (.lf 16099315 17381753) (.lf 16099315 17381753)) (.lf 22402274 22402274)) (.spT (.spC (.lf 16013013 17287462) (.lf 16013013 17287462)) (.lf 22303109 22303109))) (.spC (.spT (.lf 28027463 28027463) (.lf 29600191 31978809)) (.spT (.lf 27916845 27916845) (.lf 29484790 31863409)))) (.spT (.spC (.spT (.spC (.lf 15940222 17207893) (.lf 15940222 17207893)) (.lf 22205432 22205432)) (.spT (.spC (.lf 15839580 17099580) (.lf 15839580 17099580)) (.lf 22109210 22109210))) (.spC (.spT (.lf 27807930 27807930) (.lf 29355561 31718771)) (.spT (.lf 27700684 27700684) (.lf 29255420 31618631)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 15793094 17064448) (.lf 15793094 17064448)) (.lf 22014413 22014413)) (.spT (.spC (.lf 15685762 16940663) (.lf 15685762 16940663)) (.lf 21921010 21921010))) (.spC (.spT (.lf 27595069 27595069) (.lf 29149154 31510674)) (.spT (.lf 27491052 27491052) (.lf 29049669 31411189)))) (.spT (.spC (.spT (.spC (.lf 15632200 16887793) (.lf 15601669 16857261)) (.lf 21828971 21828971)) (.spT (.spC (.lf 15563672 16820203) (.lf 15518075 16767007)) (.lf 21738269 21738269))) (.spC (.spT (.lf 27388599 27388599) (.lf 28950571 31309031)) (.spT (.lf 27287676 27287676) (.lf 28823533 31196108))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14743769 14743769) (.lf 15480192 16730279)) (.spT (.lf 14705605 14705605) (.lf 15434840 16684927))) (.lf 21648875 21648875)) (.spT (.spC (.lf 15356914 16607725) (.spT (.lf 14630056 14630056) (.lf 15356914 16600226))) (.lf 21560763 21560763))) (.spC (.spT (.lf 27188253 27188253) (.lf 28738985 31096065)) (.spT (.lf 27090297 27090297) (.lf 28641043 30998123)))) (.spT (.spC (.spT (.spC (.lf 15279201 16533981) (.spT (.lf 14555528 14555528) (.lf 15279201 16519060))) (.lf 21473907 21473907)) (.spT (.spC (.spT (.lf 14518641 14518641) (.lf 15256950 16503931)) (.spT (.lf 14482002 14482002) (.lf 15219810 16459364))) (.lf 21388280 21388280))) (.spC (.spT (.lf 26993779 26993779) (.lf 28543197 30897168)) (.spT (.lf 26898670 26898670) (.lf 28418129 30758204))))))) = true) :=
  ⟨c4_B1b_sub_68, c4_B1b_sub_69, c4_B1b_sub_70, c4_B1b_bot_s1_0, c4_B1b_sub_72⟩
