-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P07_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:36:40.31883+00:00
-- url     : https://prove2.me/submissions/d09fff85-34cc-42a1-95d5-e0c2fd76bab8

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_122_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 194774482 194774482) (.lf 205872593 222624110)) (.spT (.lf 194374055 194374055) (.lf 205671937 222122471))) (.lf 281571756 307185561)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_122_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 194054832 194054832) (.lf 205471135 221634706)) (.spT (.lf 193810416 193810416) (.lf 205370954 221233982))) (.lf 281159700 306172589)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_122_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 193635117 193635117) (.lf 205270773 220821779)) (.spT (.lf 193523863 193523863) (.lf 205370954 220621417))) (.lf 281159700 304509979)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_122_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 193472116 193472116) (.lf 205370954 220504336)) (.spT (.lf 193475805 193475805) (.lf 205571609 220404008))) (.lf 281571756 304214858)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_122_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 193531273 193531273) (.lf 205667634 220318678)) (.spT (.lf 193635223 193635223) (.lf 205969199 220318678))) (.lf 282116336 304291624)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_122_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 193784677 193784677) (.lf 206271355 220434023)) (.spT (.lf 193976944 193976944) (.lf 206573806 220534840))) (.lf 282944466 304653465)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_122_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 194209581 194209581) (.lf 206873896 220646701)) (.spT (.lf 194480371 194480371) (.lf 207379947 220950332))) (.lf 284048639 305296015)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_122_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 194787298 194787298) (.lf 207785284 221142168)) (.spT (.lf 195128525 195128525) (.lf 208293814 221447286))) (.lf 285439671 306104317)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_122 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 194774482 194774482) (.lf 205872593 222624110)) (.spT (.lf 194374055 194374055) (.lf 205671937 222122471))) (.lf 281571756 307185561)) (.spT (.spC (.spT (.lf 194054832 194054832) (.lf 205471135 221634706)) (.spT (.lf 193810416 193810416) (.lf 205370954 221233982))) (.lf 281159700 306172589))) (.spC (.spT (.spC (.spT (.lf 193635117 193635117) (.lf 205270773 220821779)) (.spT (.lf 193523863 193523863) (.lf 205370954 220621417))) (.lf 281159700 304509979)) (.spT (.spC (.spT (.lf 193472116 193472116) (.lf 205370954 220504336)) (.spT (.lf 193475805 193475805) (.lf 205571609 220404008))) (.lf 281571756 304214858)))) (.spC (.spC (.spT (.spC (.spT (.lf 193531273 193531273) (.lf 205667634 220318678)) (.spT (.lf 193635223 193635223) (.lf 205969199 220318678))) (.lf 282116336 304291624)) (.spT (.spC (.spT (.lf 193784677 193784677) (.lf 206271355 220434023)) (.spT (.lf 193976944 193976944) (.lf 206573806 220534840))) (.lf 282944466 304653465))) (.spC (.spT (.spC (.spT (.lf 194209581 194209581) (.lf 206873896 220646701)) (.spT (.lf 194480371 194480371) (.lf 207379947 220950332))) (.lf 284048639 305296015)) (.spT (.spC (.spT (.lf 194787298 194787298) (.lf 207785284 221142168)) (.spT (.lf 195128525 195128525) (.lf 208293814 221447286))) (.lf 285439671 306104317))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B1a_sub_122_p0 c4_B1a_sub_122_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B1a_sub_122_p2 c4_B1a_sub_122_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B1a_sub_122_p4 c4_B1a_sub_122_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B1a_sub_122_p6 c4_B1a_sub_122_p7)))

private theorem c4_B1a_sub_123_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 355629477 392066641) (.lf 392418733 434604219)) (.spT (.lf 355246256 390532257) (.lf 392418733 433069835))) (.spC (.lf 538284674 606071642) (.lf 538284674 606071642))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_123_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 355801171 389947405) (.lf 392608189 432122113)) (.spT (.lf 356672379 389459604) (.lf 393569522 431737580))) (.spC (.lf 539599487 603096876) (.lf 539599487 603096876))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_123_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 357622324 389368371) (.lf 394617737 431758949)) (.spT (.lf 359193906 389760138) (.lf 396351897 432337002))) (.spC (.lf 543287675 603904125) (.lf 543287675 603904125))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_123_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 360682264 390297740) (.lf 397994222 433051026)) (.spT (.lf 362808092 391414106) (.lf 400339964 434419375))) (.spC (.lf 548614025 606592492) (.lf 548614025 606592492))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_123 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 355629477 392066641) (.lf 392418733 434604219)) (.spT (.lf 355246256 390532257) (.lf 392418733 433069835))) (.spC (.lf 538284674 606071642) (.lf 538284674 606071642))) (.spT (.spC (.spT (.lf 355801171 389947405) (.lf 392608189 432122113)) (.spT (.lf 356672379 389459604) (.lf 393569522 431737580))) (.spC (.lf 539599487 603096876) (.lf 539599487 603096876)))) (.spC (.spT (.spC (.spT (.lf 357622324 389368371) (.lf 394617737 431758949)) (.spT (.lf 359193906 389760138) (.lf 396351897 432337002))) (.spC (.lf 543287675 603904125) (.lf 543287675 603904125))) (.spT (.spC (.spT (.lf 360682264 390297740) (.lf 397994222 433051026)) (.spT (.lf 362808092 391414106) (.lf 400339964 434419375))) (.spC (.lf 548614025 606592492) (.lf 548614025 606592492))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B1a_sub_123_p0 c4_B1a_sub_123_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B1a_sub_123_p2 c4_B1a_sub_123_p3))

private theorem c4_B1a_sub_124_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 678904326 780103209) (.lf 749135808 867892561)) (.spT (.lf 682364646 776914903) (.lf 751334837 863494503))) (.spC (.lf 1020403405 1217777971) (.lf 1020403405 1217777971))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_124_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 687445357 777441861) (.lf 756929081 863187733)) (.spT (.lf 694053035 779405285) (.lf 837650214 952918544))) (.spC (.lf 1033943481 1214597873) (.lf 1033943481 1214597873))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_124 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 678904326 780103209) (.lf 749135808 867892561)) (.spT (.lf 682364646 776914903) (.lf 751334837 863494503))) (.spC (.lf 1020403405 1217777971) (.lf 1020403405 1217777971))) (.spT (.spC (.spT (.lf 687445357 777441861) (.lf 756929081 863187733)) (.spT (.lf 694053035 779405285) (.lf 837650214 952918544))) (.spC (.lf 1033943481 1214597873) (.lf 1033943481 1214597873)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B1a_sub_124_p0 c4_B1a_sub_124_p1)

theorem c4_B1a_sub_125 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1277551784 1572985662) (.lf 1524289254 1929384228)) (.spT (.lf 1295564476 1567213461) (.lf 1533638290 1916019282))) (.spC (.spT (.lf 1743603076 2290761744) (.lf 1953414234 2652505120)) (.spT (.lf 1759018034 2260073965) (.lf 1970684105 2606768391)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B1a_sub_127_p0 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 16375552 17108105) (.lf 16375552 17076121)) (.lf 21880371 21880371)) (.spT (.spC (.lf 16351634 17084295) (.lf 16351634 17044374)) (.lf 21860275 21860275))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_127_p1 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26998322 26998322) (.lf 28866787 30125043)) (.spT (.lf 26980033 26980033) (.lf 28852678 30110934))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_127_p2 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spT (.spC (.spC (.lf 16340531 17029035) (.lf 16340531 17029035)) (.spT (.lf 15416236 15416236) (.lf 16324573 17005099))) (.lf 21830387 21830387)) (.spT (.lf 26952876 26952876) (.lf 28852698 30068356))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_127_p3 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15394247 15394247) (.lf 16295826 16982427)) (.spT (.lf 15372378 15372378) (.lf 16279920 16966521))) (.lf 21791008 21791008)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_127_p4 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15350628 15350628) (.lf 16256092 16941698)) (.spT (.lf 15328996 15328996) (.lf 16240217 16925823))) (.lf 21752162 21752162)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_127_p5 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26917177 26917177) (.lf 28796373 30042215)) (.spT (.lf 26882054 26882054) (.lf 28768252 30014093))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_127_p6 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15307482 15307482) (.lf 16219460 16894352)) (.spT (.lf 15286084 15286084) (.lf 16195735 16870627))) (.lf 21713841 21713841)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_127_p7 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15264802 15264802) (.lf 16179919 16855025)) (.spT (.lf 15243635 15243635) (.lf 16156241 16831347))) (.lf 21676037 21676037)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_127_p8 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26847498 26847498) (.lf 28740150 29968065)) (.spT (.lf 26813504 26813504) (.lf 28712125 29940040))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_127_p9 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15222582 15222582) (.lf 16143334 16817907)) (.spT (.lf 15201642 15201642) (.lf 16111896 16786469))) (.lf 21638744 21638744)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_127_p10 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15180815 15180815) (.lf 16103929 16769593)) (.spT (.lf 15160099 15160099) (.lf 16080397 16746061))) (.lf 21601955 21601955)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_127_p11 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26780061 26780061) (.lf 28670086 29893937)) (.spT (.lf 26747165 26747165) (.lf 28642116 29865966))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_127 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 16375552 17108105) (.lf 16375552 17076121)) (.lf 21880371 21880371)) (.spT (.spC (.lf 16351634 17084295) (.lf 16351634 17044374)) (.lf 21860275 21860275))) (.spC (.spT (.lf 26998322 26998322) (.lf 28866787 30125043)) (.spT (.lf 26980033 26980033) (.lf 28852678 30110934)))) (.spT (.spT (.spC (.spC (.lf 16340531 17029035) (.lf 16340531 17029035)) (.spT (.lf 15416236 15416236) (.lf 16324573 17005099))) (.lf 21830387 21830387)) (.spT (.lf 26952876 26952876) (.lf 28852698 30068356)))) (.spT (.spC (.spT (.spC (.spT (.lf 15394247 15394247) (.lf 16295826 16982427)) (.spT (.lf 15372378 15372378) (.lf 16279920 16966521))) (.lf 21791008 21791008)) (.spT (.spC (.spT (.lf 15350628 15350628) (.lf 16256092 16941698)) (.spT (.lf 15328996 15328996) (.lf 16240217 16925823))) (.lf 21752162 21752162))) (.spC (.spT (.lf 26917177 26917177) (.lf 28796373 30042215)) (.spT (.lf 26882054 26882054) (.lf 28768252 30014093))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15307482 15307482) (.lf 16219460 16894352)) (.spT (.lf 15286084 15286084) (.lf 16195735 16870627))) (.lf 21713841 21713841)) (.spT (.spC (.spT (.lf 15264802 15264802) (.lf 16179919 16855025)) (.spT (.lf 15243635 15243635) (.lf 16156241 16831347))) (.lf 21676037 21676037))) (.spC (.spT (.lf 26847498 26847498) (.lf 28740150 29968065)) (.spT (.lf 26813504 26813504) (.lf 28712125 29940040)))) (.spT (.spC (.spT (.spC (.spT (.lf 15222582 15222582) (.lf 16143334 16817907)) (.spT (.lf 15201642 15201642) (.lf 16111896 16786469))) (.lf 21638744 21638744)) (.spT (.spC (.spT (.lf 15180815 15180815) (.lf 16103929 16769593)) (.spT (.lf 15160099 15160099) (.lf 16080397 16746061))) (.lf 21601955 21601955))) (.spC (.spT (.lf 26780061 26780061) (.lf 28670086 29893937)) (.spT (.lf 26747165 26747165) (.lf 28642116 29865966)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1a_sub_127_p0 c4_B1a_sub_127_p1) c4_B1a_sub_127_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩) (by decide +kernel) c4_B1a_sub_127_p3 c4_B1a_sub_127_p4) c4_B1a_sub_127_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩) (by decide +kernel) c4_B1a_sub_127_p6 c4_B1a_sub_127_p7) c4_B1a_sub_127_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩) (by decide +kernel) c4_B1a_sub_127_p9 c4_B1a_sub_127_p10) c4_B1a_sub_127_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 194774482 194774482) (.lf 205872593 222624110)) (.spT (.lf 194374055 194374055) (.lf 205671937 222122471))) (.lf 281571756 307185561)) (.spT (.spC (.spT (.lf 194054832 194054832) (.lf 205471135 221634706)) (.spT (.lf 193810416 193810416) (.lf 205370954 221233982))) (.lf 281159700 306172589))) (.spC (.spT (.spC (.spT (.lf 193635117 193635117) (.lf 205270773 220821779)) (.spT (.lf 193523863 193523863) (.lf 205370954 220621417))) (.lf 281159700 304509979)) (.spT (.spC (.spT (.lf 193472116 193472116) (.lf 205370954 220504336)) (.spT (.lf 193475805 193475805) (.lf 205571609 220404008))) (.lf 281571756 304214858)))) (.spC (.spC (.spT (.spC (.spT (.lf 193531273 193531273) (.lf 205667634 220318678)) (.spT (.lf 193635223 193635223) (.lf 205969199 220318678))) (.lf 282116336 304291624)) (.spT (.spC (.spT (.lf 193784677 193784677) (.lf 206271355 220434023)) (.spT (.lf 193976944 193976944) (.lf 206573806 220534840))) (.lf 282944466 304653465))) (.spC (.spT (.spC (.spT (.lf 194209581 194209581) (.lf 206873896 220646701)) (.spT (.lf 194480371 194480371) (.lf 207379947 220950332))) (.lf 284048639 305296015)) (.spT (.spC (.spT (.lf 194787298 194787298) (.lf 207785284 221142168)) (.spT (.lf 195128525 195128525) (.lf 208293814 221447286))) (.lf 285439671 306104317))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 355629477 392066641) (.lf 392418733 434604219)) (.spT (.lf 355246256 390532257) (.lf 392418733 433069835))) (.spC (.lf 538284674 606071642) (.lf 538284674 606071642))) (.spT (.spC (.spT (.lf 355801171 389947405) (.lf 392608189 432122113)) (.spT (.lf 356672379 389459604) (.lf 393569522 431737580))) (.spC (.lf 539599487 603096876) (.lf 539599487 603096876)))) (.spC (.spT (.spC (.spT (.lf 357622324 389368371) (.lf 394617737 431758949)) (.spT (.lf 359193906 389760138) (.lf 396351897 432337002))) (.spC (.lf 543287675 603904125) (.lf 543287675 603904125))) (.spT (.spC (.spT (.lf 360682264 390297740) (.lf 397994222 433051026)) (.spT (.lf 362808092 391414106) (.lf 400339964 434419375))) (.spC (.lf 548614025 606592492) (.lf 548614025 606592492))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 678904326 780103209) (.lf 749135808 867892561)) (.spT (.lf 682364646 776914903) (.lf 751334837 863494503))) (.spC (.lf 1020403405 1217777971) (.lf 1020403405 1217777971))) (.spT (.spC (.spT (.lf 687445357 777441861) (.lf 756929081 863187733)) (.spT (.lf 694053035 779405285) (.lf 837650214 952918544))) (.spC (.lf 1033943481 1214597873) (.lf 1033943481 1214597873)))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1277551784 1572985662) (.lf 1524289254 1929384228)) (.spT (.lf 1295564476 1567213461) (.lf 1533638290 1916019282))) (.spC (.spT (.lf 1743603076 2290761744) (.lf 1953414234 2652505120)) (.spT (.lf 1759018034 2260073965) (.lf 1970684105 2606768391)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 16375552 17108105) (.lf 16375552 17076121)) (.lf 21880371 21880371)) (.spT (.spC (.lf 16351634 17084295) (.lf 16351634 17044374)) (.lf 21860275 21860275))) (.spC (.spT (.lf 26998322 26998322) (.lf 28866787 30125043)) (.spT (.lf 26980033 26980033) (.lf 28852678 30110934)))) (.spT (.spT (.spC (.spC (.lf 16340531 17029035) (.lf 16340531 17029035)) (.spT (.lf 15416236 15416236) (.lf 16324573 17005099))) (.lf 21830387 21830387)) (.spT (.lf 26952876 26952876) (.lf 28852698 30068356)))) (.spT (.spC (.spT (.spC (.spT (.lf 15394247 15394247) (.lf 16295826 16982427)) (.spT (.lf 15372378 15372378) (.lf 16279920 16966521))) (.lf 21791008 21791008)) (.spT (.spC (.spT (.lf 15350628 15350628) (.lf 16256092 16941698)) (.spT (.lf 15328996 15328996) (.lf 16240217 16925823))) (.lf 21752162 21752162))) (.spC (.spT (.lf 26917177 26917177) (.lf 28796373 30042215)) (.spT (.lf 26882054 26882054) (.lf 28768252 30014093))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15307482 15307482) (.lf 16219460 16894352)) (.spT (.lf 15286084 15286084) (.lf 16195735 16870627))) (.lf 21713841 21713841)) (.spT (.spC (.spT (.lf 15264802 15264802) (.lf 16179919 16855025)) (.spT (.lf 15243635 15243635) (.lf 16156241 16831347))) (.lf 21676037 21676037))) (.spC (.spT (.lf 26847498 26847498) (.lf 28740150 29968065)) (.spT (.lf 26813504 26813504) (.lf 28712125 29940040)))) (.spT (.spC (.spT (.spC (.spT (.lf 15222582 15222582) (.lf 16143334 16817907)) (.spT (.lf 15201642 15201642) (.lf 16111896 16786469))) (.lf 21638744 21638744)) (.spT (.spC (.spT (.lf 15180815 15180815) (.lf 16103929 16769593)) (.spT (.lf 15160099 15160099) (.lf 16080397 16746061))) (.lf 21601955 21601955))) (.spC (.spT (.lf 26780061 26780061) (.lf 28670086 29893937)) (.spT (.lf 26747165 26747165) (.lf 28642116 29865966)))))) = true) :=
  ⟨c4_B1a_sub_122, c4_B1a_sub_123, c4_B1a_sub_124, c4_B1a_sub_125, c4_B1a_bot_s1_2, c4_B1a_sub_127⟩
