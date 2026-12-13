-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:14:39.966705+00:00
-- url     : https://prove2.me/submissions/e6b8d1c0-e5e9-4127-9079-dc50cb2571ad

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

private theorem c4_B8_sub_65_p0 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 99710473 144752023) (.lf 117091197 169908335)) (.spT (.lf 99710473 143780075) (.lf 117091197 168936387))) (.spC (.spT (.lf 99807846 142898297) (.lf 117205544 168079176)) (.spT (.lf 99905315 142072497) (.lf 117320003 167277966)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_65_p1 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 100002213 141304064) (.lf 117433791 166533980)) (.spT (.lf 99967909 140795789) (.lf 117663378 165845219))) (.spC (.spT (.lf 100163350 140171725) (.lf 117893415 165270128)) (.spT (.lf 100589884 139777153) (.lf 118123900 164693914)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_65_p2 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 100368189 139252367) (.lf 118406712 164228783)) (.spT (.lf 100613588 138785996) (.lf 118696215 163823479))) (.spC (.spT (.lf 100908644 138770923) (.lf 119044299 163416813)) (.spT (.lf 101671235 138349132) (.lf 119393744 163067368)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_65_p3 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 101551312 138031198) (.lf 119802469 162834053)) (.spT (.lf 101898920 137711965) (.lf 120212551 162599720))) (.spC (.spT (.lf 102297549 137379698) (.lf 120682822 162364814)) (.spT (.lf 102597541 137543289) (.lf 121036731 162128875)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_65 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 99710473 144752023) (.lf 117091197 169908335)) (.spT (.lf 99710473 143780075) (.lf 117091197 168936387))) (.spC (.spT (.lf 99807846 142898297) (.lf 117205544 168079176)) (.spT (.lf 99905315 142072497) (.lf 117320003 167277966)))) (.spC (.spC (.spT (.lf 100002213 141304064) (.lf 117433791 166533980)) (.spT (.lf 99967909 140795789) (.lf 117663378 165845219))) (.spC (.spT (.lf 100163350 140171725) (.lf 117893415 165270128)) (.spT (.lf 100589884 139777153) (.lf 118123900 164693914))))) (.spC (.spC (.spC (.spT (.lf 100368189 139252367) (.lf 118406712 164228783)) (.spT (.lf 100613588 138785996) (.lf 118696215 163823479))) (.spC (.spT (.lf 100908644 138770923) (.lf 119044299 163416813)) (.spT (.lf 101671235 138349132) (.lf 119393744 163067368)))) (.spC (.spC (.spT (.lf 101551312 138031198) (.lf 119802469 162834053)) (.spT (.lf 101898920 137711965) (.lf 120212551 162599720))) (.spC (.spT (.lf 102297549 137379698) (.lf 120682822 162364814)) (.spT (.lf 102597541 137543289) (.lf 121036731 162128875)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B8_sub_65_p0 c4_B8_sub_65_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B8_sub_65_p2 c4_B8_sub_65_p3))

private theorem c4_B8_sub_66_p0 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 186035726 270898223) (.lf 220486787 321713537)) (.spT (.lf 186763851 268759358) (.lf 221349749 318908911))) (.spC (.spT (.lf 187675610 266570117) (.lf 222430353 316530060)) (.spT (.lf 188410153 265069576) (.lf 223300922 314788922)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_66_p1 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 189696151 263844456) (.lf 224825068 313464051)) (.spT (.lf 190964145 262573015) (.lf 226590132 312360885))) (.spC (.spT (.lf 192231610 261741194) (.lf 228358665 311694652)) (.spT (.lf 194379388 261751699) (.lf 230375571 311246450)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_66 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 186035726 270898223) (.lf 220486787 321713537)) (.spT (.lf 186763851 268759358) (.lf 221349749 318908911))) (.spC (.spT (.lf 187675610 266570117) (.lf 222430353 316530060)) (.spT (.lf 188410153 265069576) (.lf 223300922 314788922)))) (.spC (.spC (.spT (.lf 189696151 263844456) (.lf 224825068 313464051)) (.spT (.lf 190964145 262573015) (.lf 226590132 312360885))) (.spC (.spT (.lf 192231610 261741194) (.lf 228358665 311694652)) (.spT (.lf 194379388 261751699) (.lf 230375571 311246450))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B8_sub_66_p0 c4_B8_sub_66_p1)

theorem c4_B8_sub_67 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 357620896 522724327) (.lf 423846988 623719117)) (.spT (.lf 361481377 516662268) (.lf 428422372 615400236))) (.spC (.spT (.lf 366787325 512249676) (.lf 434710903 610738865)) (.spT (.lf 372930561 510185201) (.lf 441991775 608597432)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_68 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 687397472 1018121932) (.lf 687397472 1018121932)) (.lf 814693300 1217021663)) (.spT (.lf 709176402 1001532513) (.lf 840505365 1195242733))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_69 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1305670324 1963365738) (.lf 1305670324 1963365738)) (.lf 1740893765 2666877602)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B8_sub_71_p0 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 15266910 20296944) (.lf 17605085 23391588)) (.spT (.lf 15266910 20262627) (.lf 17605085 23357270))) (.lf 22267903 29568641)) (.spT (.spT (.lf 15222270 20171949) (.lf 17553608 23257545)) (.lf 22246157 29514276))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p1 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15222270 20165951) (.lf 17553608 23251546)) (.spT (.lf 15192568 20103470) (.lf 17519357 23183045))) (.lf 22224453 29416547)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p2 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15177749 20045106) (.lf 17502269 23121677)) (.spT (.lf 15155527 19989818) (.lf 17476644 23061884))) (.lf 26846810 35532660)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p3 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15065169 19867432) (.lf 17451056 23003169)) (.spT (.lf 15103751 19873363) (.lf 17416938 22934934))) (.lf 26807502 35404510)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p4 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15019839 19759159) (.lf 17398546 22885461)) (.spT (.lf 14997901 19704432) (.lf 17373134 22826167))) (.lf 26841501 35262856)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p5 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14975935 19647183) (.lf 17347690 22764346)) (.spT (.lf 14961339 19591043) (.lf 17330782 22705168))) (.lf 26789128 35142953)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p6 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14932132 19546324) (.lf 17296949 22654369)) (.spT (.lf 14917549 19498684) (.lf 17280057 22603695))) (.lf 26762941 35029322)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p7 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14895740 19438707) (.lf 17254794 22539178)) (.spT (.lf 14881179 19391137) (.lf 17237927 22488577))) (.lf 26723814 34912905)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p8 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14858223 19341523) (.lf 17211335 22434185)) (.spT (.lf 14776589 19294258) (.lf 17194576 22383908))) (.lf 26685446 34808917)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p9 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14747757 19177752) (.lf 17161026 22328409)) (.spT (.lf 14733383 19130644) (.lf 17144300 22278230))) (.lf 26719015 34764633)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p10 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14719033 19082393) (.lf 17127602 22226914)) (.spT (.lf 14697482 19036843) (.lf 17102525 22176760))) (.lf 26706019 34665448)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p11 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14675974 18984786) (.lf 17077497 22120108)) (.spT (.lf 14661635 18937794) (.lf 17060812 22070052))) (.lf 26653910 34567743)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p12 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14647324 18890246) (.lf 17044159 22019447)) (.spT (.lf 14625836 18853163) (.lf 17019155 21977774))) (.lf 26627893 34454931)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p13 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14616795 18801480) (.lf 17008634 21924159)) (.spT (.lf 14588330 18757877) (.lf 16975512 21874475))) (.lf 26759348 34435063)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p14 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14581214 18718631) (.lf 16967231 21833709)) (.spT (.lf 14566988 18672010) (.lf 16950677 21784049))) (.lf 26746295 34346787)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_71_p15 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14479547 18630613) (.lf 16925863 21738095)) (.spT (.lf 14472474 18590787) (.lf 16917595 21696752))) (.lf 26720188 34255497)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_71 :
    evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15266910 20296944) (.lf 17605085 23391588)) (.spT (.lf 15266910 20262627) (.lf 17605085 23357270))) (.lf 22267903 29568641)) (.spT (.spT (.lf 15222270 20171949) (.lf 17553608 23257545)) (.lf 22246157 29514276))) (.spT (.spC (.spT (.lf 15222270 20165951) (.lf 17553608 23251546)) (.spT (.lf 15192568 20103470) (.lf 17519357 23183045))) (.lf 22224453 29416547))) (.spC (.spT (.spC (.spT (.lf 15177749 20045106) (.lf 17502269 23121677)) (.spT (.lf 15155527 19989818) (.lf 17476644 23061884))) (.lf 26846810 35532660)) (.spT (.spC (.spT (.lf 15065169 19867432) (.lf 17451056 23003169)) (.spT (.lf 15103751 19873363) (.lf 17416938 22934934))) (.lf 26807502 35404510)))) (.spC (.spC (.spT (.spC (.spT (.lf 15019839 19759159) (.lf 17398546 22885461)) (.spT (.lf 14997901 19704432) (.lf 17373134 22826167))) (.lf 26841501 35262856)) (.spT (.spC (.spT (.lf 14975935 19647183) (.lf 17347690 22764346)) (.spT (.lf 14961339 19591043) (.lf 17330782 22705168))) (.lf 26789128 35142953))) (.spC (.spT (.spC (.spT (.lf 14932132 19546324) (.lf 17296949 22654369)) (.spT (.lf 14917549 19498684) (.lf 17280057 22603695))) (.lf 26762941 35029322)) (.spT (.spC (.spT (.lf 14895740 19438707) (.lf 17254794 22539178)) (.spT (.lf 14881179 19391137) (.lf 17237927 22488577))) (.lf 26723814 34912905))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14858223 19341523) (.lf 17211335 22434185)) (.spT (.lf 14776589 19294258) (.lf 17194576 22383908))) (.lf 26685446 34808917)) (.spT (.spC (.spT (.lf 14747757 19177752) (.lf 17161026 22328409)) (.spT (.lf 14733383 19130644) (.lf 17144300 22278230))) (.lf 26719015 34764633))) (.spC (.spT (.spC (.spT (.lf 14719033 19082393) (.lf 17127602 22226914)) (.spT (.lf 14697482 19036843) (.lf 17102525 22176760))) (.lf 26706019 34665448)) (.spT (.spC (.spT (.lf 14675974 18984786) (.lf 17077497 22120108)) (.spT (.lf 14661635 18937794) (.lf 17060812 22070052))) (.lf 26653910 34567743)))) (.spC (.spC (.spT (.spC (.spT (.lf 14647324 18890246) (.lf 17044159 22019447)) (.spT (.lf 14625836 18853163) (.lf 17019155 21977774))) (.lf 26627893 34454931)) (.spT (.spC (.spT (.lf 14616795 18801480) (.lf 17008634 21924159)) (.spT (.lf 14588330 18757877) (.lf 16975512 21874475))) (.lf 26759348 34435063))) (.spC (.spT (.spC (.spT (.lf 14581214 18718631) (.lf 16967231 21833709)) (.spT (.lf 14566988 18672010) (.lf 16950677 21784049))) (.lf 26746295 34346787)) (.spT (.spC (.spT (.lf 14479547 18630613) (.lf 16925863 21738095)) (.spT (.lf 14472474 18590787) (.lf 16917595 21696752))) (.lf 26720188 34255497)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B8_sub_71_p0 c4_B8_sub_71_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B8_sub_71_p2 c4_B8_sub_71_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B8_sub_71_p4 c4_B8_sub_71_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B8_sub_71_p6 c4_B8_sub_71_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B8_sub_71_p8 c4_B8_sub_71_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B8_sub_71_p10 c4_B8_sub_71_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B8_sub_71_p12 c4_B8_sub_71_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B8_sub_71_p14 c4_B8_sub_71_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 99710473 144752023) (.lf 117091197 169908335)) (.spT (.lf 99710473 143780075) (.lf 117091197 168936387))) (.spC (.spT (.lf 99807846 142898297) (.lf 117205544 168079176)) (.spT (.lf 99905315 142072497) (.lf 117320003 167277966)))) (.spC (.spC (.spT (.lf 100002213 141304064) (.lf 117433791 166533980)) (.spT (.lf 99967909 140795789) (.lf 117663378 165845219))) (.spC (.spT (.lf 100163350 140171725) (.lf 117893415 165270128)) (.spT (.lf 100589884 139777153) (.lf 118123900 164693914))))) (.spC (.spC (.spC (.spT (.lf 100368189 139252367) (.lf 118406712 164228783)) (.spT (.lf 100613588 138785996) (.lf 118696215 163823479))) (.spC (.spT (.lf 100908644 138770923) (.lf 119044299 163416813)) (.spT (.lf 101671235 138349132) (.lf 119393744 163067368)))) (.spC (.spC (.spT (.lf 101551312 138031198) (.lf 119802469 162834053)) (.spT (.lf 101898920 137711965) (.lf 120212551 162599720))) (.spC (.spT (.lf 102297549 137379698) (.lf 120682822 162364814)) (.spT (.lf 102597541 137543289) (.lf 121036731 162128875)))))) = true) ∧
    (evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 186035726 270898223) (.lf 220486787 321713537)) (.spT (.lf 186763851 268759358) (.lf 221349749 318908911))) (.spC (.spT (.lf 187675610 266570117) (.lf 222430353 316530060)) (.spT (.lf 188410153 265069576) (.lf 223300922 314788922)))) (.spC (.spC (.spT (.lf 189696151 263844456) (.lf 224825068 313464051)) (.spT (.lf 190964145 262573015) (.lf 226590132 312360885))) (.spC (.spT (.lf 192231610 261741194) (.lf 228358665 311694652)) (.spT (.lf 194379388 261751699) (.lf 230375571 311246450))))) = true) ∧
    (evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 357620896 522724327) (.lf 423846988 623719117)) (.spT (.lf 361481377 516662268) (.lf 428422372 615400236))) (.spC (.spT (.lf 366787325 512249676) (.lf 434710903 610738865)) (.spT (.lf 372930561 510185201) (.lf 441991775 608597432)))) = true) ∧
    (evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 687397472 1018121932) (.lf 687397472 1018121932)) (.lf 814693300 1217021663)) (.spT (.lf 709176402 1001532513) (.lf 840505365 1195242733))) = true) ∧
    (evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1305670324 1963365738) (.lf 1305670324 1963365738)) (.lf 1740893765 2666877602)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B8_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15266910 20296944) (.lf 17605085 23391588)) (.spT (.lf 15266910 20262627) (.lf 17605085 23357270))) (.lf 22267903 29568641)) (.spT (.spT (.lf 15222270 20171949) (.lf 17553608 23257545)) (.lf 22246157 29514276))) (.spT (.spC (.spT (.lf 15222270 20165951) (.lf 17553608 23251546)) (.spT (.lf 15192568 20103470) (.lf 17519357 23183045))) (.lf 22224453 29416547))) (.spC (.spT (.spC (.spT (.lf 15177749 20045106) (.lf 17502269 23121677)) (.spT (.lf 15155527 19989818) (.lf 17476644 23061884))) (.lf 26846810 35532660)) (.spT (.spC (.spT (.lf 15065169 19867432) (.lf 17451056 23003169)) (.spT (.lf 15103751 19873363) (.lf 17416938 22934934))) (.lf 26807502 35404510)))) (.spC (.spC (.spT (.spC (.spT (.lf 15019839 19759159) (.lf 17398546 22885461)) (.spT (.lf 14997901 19704432) (.lf 17373134 22826167))) (.lf 26841501 35262856)) (.spT (.spC (.spT (.lf 14975935 19647183) (.lf 17347690 22764346)) (.spT (.lf 14961339 19591043) (.lf 17330782 22705168))) (.lf 26789128 35142953))) (.spC (.spT (.spC (.spT (.lf 14932132 19546324) (.lf 17296949 22654369)) (.spT (.lf 14917549 19498684) (.lf 17280057 22603695))) (.lf 26762941 35029322)) (.spT (.spC (.spT (.lf 14895740 19438707) (.lf 17254794 22539178)) (.spT (.lf 14881179 19391137) (.lf 17237927 22488577))) (.lf 26723814 34912905))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14858223 19341523) (.lf 17211335 22434185)) (.spT (.lf 14776589 19294258) (.lf 17194576 22383908))) (.lf 26685446 34808917)) (.spT (.spC (.spT (.lf 14747757 19177752) (.lf 17161026 22328409)) (.spT (.lf 14733383 19130644) (.lf 17144300 22278230))) (.lf 26719015 34764633))) (.spC (.spT (.spC (.spT (.lf 14719033 19082393) (.lf 17127602 22226914)) (.spT (.lf 14697482 19036843) (.lf 17102525 22176760))) (.lf 26706019 34665448)) (.spT (.spC (.spT (.lf 14675974 18984786) (.lf 17077497 22120108)) (.spT (.lf 14661635 18937794) (.lf 17060812 22070052))) (.lf 26653910 34567743)))) (.spC (.spC (.spT (.spC (.spT (.lf 14647324 18890246) (.lf 17044159 22019447)) (.spT (.lf 14625836 18853163) (.lf 17019155 21977774))) (.lf 26627893 34454931)) (.spT (.spC (.spT (.lf 14616795 18801480) (.lf 17008634 21924159)) (.spT (.lf 14588330 18757877) (.lf 16975512 21874475))) (.lf 26759348 34435063))) (.spC (.spT (.spC (.spT (.lf 14581214 18718631) (.lf 16967231 21833709)) (.spT (.lf 14566988 18672010) (.lf 16950677 21784049))) (.lf 26746295 34346787)) (.spT (.spC (.spT (.lf 14479547 18630613) (.lf 16925863 21738095)) (.spT (.lf 14472474 18590787) (.lf 16917595 21696752))) (.lf 26720188 34255497)))))) = true) :=
  ⟨c4_B8_sub_65, c4_B8_sub_66, c4_B8_sub_67, c4_B8_sub_68, c4_B8_sub_69, c4_B8_bot_s1_2, c4_B8_sub_71⟩
