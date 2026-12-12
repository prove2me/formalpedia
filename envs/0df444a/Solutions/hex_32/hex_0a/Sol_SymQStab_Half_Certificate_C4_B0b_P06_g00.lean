-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P06_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:18:18.142239+00:00
-- url     : https://prove2.me/submissions/950ae6e0-4431-48c5-8c35-763780761a79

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

private theorem c4_B0b_sub_97_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12219792 12219792) (.lf 14793421 14793421)) (.spT (.lf 12195870 12195870) (.lf 14768253 14768253))) (.spC (.spT (.lf 17367051 17367051) (.lf 18501424 18794656)) (.spT (.lf 17340636 17340636) (.lf 18474335 18767567)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_97_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12172079 12172079) (.lf 14743227 14743227)) (.spT (.lf 12148419 12148419) (.lf 14718343 14718343))) (.spC (.spT (.lf 17314375 17314375) (.lf 18447273 18740376)) (.spT (.lf 17288267 17288267) (.lf 18420264 18713367)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_97_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23786335 23786335) (.lf 28932345 28932345)) (.spT (.lf 23727639 23727639) (.lf 28868708 28868708))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_97_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12124888 12124888) (.lf 14693600 14693600)) (.spT (.lf 12101484 12101484) (.lf 14668995 14668995))) (.spC (.spT (.lf 17262312 17262312) (.lf 18399654 18691861)) (.spT (.lf 17236506 17236506) (.lf 18372728 18664935)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_97_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12078208 12078208) (.lf 14644530 14644530)) (.spT (.lf 12055058 12055058) (.lf 14620201 14620201))) (.spC (.spT (.lf 17210851 17210851) (.lf 18345893 18639212)) (.spT (.lf 17185343 17185343) (.lf 18319059 18612378)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_97_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23669666 23669666) (.lf 28805886 28805886)) (.spT (.lf 23612405 23612405) (.lf 28743866 28743866))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_97_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12032033 12032033) (.lf 14596008 14596008)) (.spT (.lf 12009132 12009132) (.lf 14571950 14571950))) (.spC (.spT (.lf 17159983 17159983) (.lf 18292297 18585901)) (.spT (.lf 17134768 17134768) (.lf 18265554 18559158)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_97_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11986354 11986354) (.lf 14548026 14548026)) (.spT (.lf 11963698 11963698) (.lf 14524235 14524235))) (.spC (.spT (.lf 17109698 17109698) (.lf 18238758 18533447)) (.spT (.lf 17084771 17084771) (.lf 18220982 18515671)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_97_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23555845 23555845) (.lf 28682635 28682635)) (.spT (.lf 23499974 23499974) (.lf 28622180 28622180))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_97_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11941163 11941163) (.lf 14500575 14500575)) (.spT (.lf 11918749 11918749) (.lf 14477047 14477047))) (.spC (.spT (.lf 17059987 17059987) (.lf 18194291 18488160)) (.spT (.lf 17035344 17035344) (.lf 18167704 18461573)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_97_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11896453 11896453) (.lf 14453647 14453647)) (.spT (.lf 11874276 11874276) (.lf 14430377 14430377))) (.spC (.spT (.lf 17010841 17010841) (.lf 18149876 18435986)) (.spT (.lf 16986478 16986478) (.lf 18114530 18409477)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_97_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23444782 23444782) (.lf 28562489 28562489)) (.spT (.lf 23390258 23390258) (.lf 28503550 28503550))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_97 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12219792 12219792) (.lf 14793421 14793421)) (.spT (.lf 12195870 12195870) (.lf 14768253 14768253))) (.spC (.spT (.lf 17367051 17367051) (.lf 18501424 18794656)) (.spT (.lf 17340636 17340636) (.lf 18474335 18767567)))) (.spT (.spC (.spT (.lf 12172079 12172079) (.lf 14743227 14743227)) (.spT (.lf 12148419 12148419) (.lf 14718343 14718343))) (.spC (.spT (.lf 17314375 17314375) (.lf 18447273 18740376)) (.spT (.lf 17288267 17288267) (.lf 18420264 18713367))))) (.spC (.spT (.lf 23786335 23786335) (.lf 28932345 28932345)) (.spT (.lf 23727639 23727639) (.lf 28868708 28868708)))) (.spT (.spC (.spT (.spC (.spT (.lf 12124888 12124888) (.lf 14693600 14693600)) (.spT (.lf 12101484 12101484) (.lf 14668995 14668995))) (.spC (.spT (.lf 17262312 17262312) (.lf 18399654 18691861)) (.spT (.lf 17236506 17236506) (.lf 18372728 18664935)))) (.spT (.spC (.spT (.lf 12078208 12078208) (.lf 14644530 14644530)) (.spT (.lf 12055058 12055058) (.lf 14620201 14620201))) (.spC (.spT (.lf 17210851 17210851) (.lf 18345893 18639212)) (.spT (.lf 17185343 17185343) (.lf 18319059 18612378))))) (.spC (.spT (.lf 23669666 23669666) (.lf 28805886 28805886)) (.spT (.lf 23612405 23612405) (.lf 28743866 28743866))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12032033 12032033) (.lf 14596008 14596008)) (.spT (.lf 12009132 12009132) (.lf 14571950 14571950))) (.spC (.spT (.lf 17159983 17159983) (.lf 18292297 18585901)) (.spT (.lf 17134768 17134768) (.lf 18265554 18559158)))) (.spT (.spC (.spT (.lf 11986354 11986354) (.lf 14548026 14548026)) (.spT (.lf 11963698 11963698) (.lf 14524235 14524235))) (.spC (.spT (.lf 17109698 17109698) (.lf 18238758 18533447)) (.spT (.lf 17084771 17084771) (.lf 18220982 18515671))))) (.spC (.spT (.lf 23555845 23555845) (.lf 28682635 28682635)) (.spT (.lf 23499974 23499974) (.lf 28622180 28622180)))) (.spT (.spC (.spT (.spC (.spT (.lf 11941163 11941163) (.lf 14500575 14500575)) (.spT (.lf 11918749 11918749) (.lf 14477047 14477047))) (.spC (.spT (.lf 17059987 17059987) (.lf 18194291 18488160)) (.spT (.lf 17035344 17035344) (.lf 18167704 18461573)))) (.spT (.spC (.spT (.lf 11896453 11896453) (.lf 14453647 14453647)) (.spT (.lf 11874276 11874276) (.lf 14430377 14430377))) (.spC (.spT (.lf 17010841 17010841) (.lf 18149876 18435986)) (.spT (.lf 16986478 16986478) (.lf 18114530 18409477))))) (.spC (.spT (.lf 23444782 23444782) (.lf 28562489 28562489)) (.spT (.lf 23390258 23390258) (.lf 28503550 28503550)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214513771944652704109570293760, 0, true⟩) (by decide +kernel) c4_B0b_sub_97_p0 c4_B0b_sub_97_p1) c4_B0b_sub_97_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214591143197108040376751489024, 0, true⟩) (by decide +kernel) c4_B0b_sub_97_p3 c4_B0b_sub_97_p4) c4_B0b_sub_97_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214668514449563376643932684288, 0, true⟩) (by decide +kernel) c4_B0b_sub_97_p6 c4_B0b_sub_97_p7) c4_B0b_sub_97_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214745885702018712911113879552, 0, true⟩) (by decide +kernel) c4_B0b_sub_97_p9 c4_B0b_sub_97_p10) c4_B0b_sub_97_p11)))

private theorem c4_B0b_sub_98_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11852216 11852216) (.lf 14407234 14407234)) (.spT (.lf 11830273 11830273) (.lf 14384218 14384218))) (.spC (.spT (.lf 16962252 16962252) (.lf 18094498 18388514)) (.spT (.lf 16938163 16938163) (.lf 18068070 18362086)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_98_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11808445 11808445) (.lf 14361327 14361327)) (.spT (.lf 11786731 11786731) (.lf 14338561 14338561))) (.spC (.spT (.lf 16914209 16914209) (.lf 18040636 18334445)) (.spT (.lf 16890391 16890391) (.lf 18023018 18316827)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_98_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23336390 23336390) (.lf 28445351 28445351)) (.spT (.lf 23283170 23283170) (.lf 28387880 28387880))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_98_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11765131 11765131) (.lf 14315918 14315918)) (.spT (.lf 11743644 11743644) (.lf 14293399 14293399))) (.spC (.spT (.lf 16866706 16866706) (.lf 17996630 18290785)) (.spT (.lf 16843153 16843153) (.lf 17970280 18264436)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_98_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11722269 11722269) (.lf 14271001 14271001)) (.spT (.lf 11701005 11701005) (.lf 14248724 14248724))) (.spC (.spT (.lf 16819732 16819732) (.lf 17943956 18239206)) (.spT (.lf 16796442 16796442) (.lf 17917684 18212934)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_98_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23230587 23230587) (.lf 28331126 28331126)) (.spT (.lf 23178630 23178630) (.lf 28275078 28275078))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_98_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11679852 11679852) (.lf 14226567 14226567)) (.spT (.lf 11658807 11658807) (.lf 14204528 14204528))) (.spC (.spT (.lf 16773281 16773281) (.lf 17897469 18192995)) (.spT (.lf 16750249 16750249) (.lf 17871264 18166790)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_98_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11637872 11637872) (.lf 14182608 14182608)) (.spT (.lf 11617044 11617044) (.lf 14160805 14160805))) (.spC (.spT (.lf 16727345 16727345) (.lf 17853846 18149222)) (.spT (.lf 16704567 16704567) (.lf 17827718 18123094)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_98_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23127291 23127291) (.lf 28219725 28219725)) (.spT (.lf 23076560 23076560) (.lf 28165056 28165056))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_98_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11596323 11596323) (.lf 14139119 14139119)) (.spT (.lf 11575708 11575708) (.lf 14117547 14117547))) (.spC (.spT (.lf 16681915 16681915) (.lf 17801629 18097362)) (.spT (.lf 16659387 16659387) (.lf 17784261 18071311)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_98_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11555198 11555198) (.lf 14096090 14096090)) (.spT (.lf 11534793 11534793) (.lf 14074747 14074747))) (.spC (.spT (.lf 16636983 16636983) (.lf 17758181 18045086)) (.spT (.lf 16614702 16614702) (.lf 17740872 18027778)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_98_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23026427 23026427) (.lf 28111061 28111061)) (.spT (.lf 22976884 22976884) (.lf 28057729 28057729))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_98 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11852216 11852216) (.lf 14407234 14407234)) (.spT (.lf 11830273 11830273) (.lf 14384218 14384218))) (.spC (.spT (.lf 16962252 16962252) (.lf 18094498 18388514)) (.spT (.lf 16938163 16938163) (.lf 18068070 18362086)))) (.spT (.spC (.spT (.lf 11808445 11808445) (.lf 14361327 14361327)) (.spT (.lf 11786731 11786731) (.lf 14338561 14338561))) (.spC (.spT (.lf 16914209 16914209) (.lf 18040636 18334445)) (.spT (.lf 16890391 16890391) (.lf 18023018 18316827))))) (.spC (.spT (.lf 23336390 23336390) (.lf 28445351 28445351)) (.spT (.lf 23283170 23283170) (.lf 28387880 28387880)))) (.spT (.spC (.spT (.spC (.spT (.lf 11765131 11765131) (.lf 14315918 14315918)) (.spT (.lf 11743644 11743644) (.lf 14293399 14293399))) (.spC (.spT (.lf 16866706 16866706) (.lf 17996630 18290785)) (.spT (.lf 16843153 16843153) (.lf 17970280 18264436)))) (.spT (.spC (.spT (.lf 11722269 11722269) (.lf 14271001 14271001)) (.spT (.lf 11701005 11701005) (.lf 14248724 14248724))) (.spC (.spT (.lf 16819732 16819732) (.lf 17943956 18239206)) (.spT (.lf 16796442 16796442) (.lf 17917684 18212934))))) (.spC (.spT (.lf 23230587 23230587) (.lf 28331126 28331126)) (.spT (.lf 23178630 23178630) (.lf 28275078 28275078))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11679852 11679852) (.lf 14226567 14226567)) (.spT (.lf 11658807 11658807) (.lf 14204528 14204528))) (.spC (.spT (.lf 16773281 16773281) (.lf 17897469 18192995)) (.spT (.lf 16750249 16750249) (.lf 17871264 18166790)))) (.spT (.spC (.spT (.lf 11637872 11637872) (.lf 14182608 14182608)) (.spT (.lf 11617044 11617044) (.lf 14160805 14160805))) (.spC (.spT (.lf 16727345 16727345) (.lf 17853846 18149222)) (.spT (.lf 16704567 16704567) (.lf 17827718 18123094))))) (.spC (.spT (.lf 23127291 23127291) (.lf 28219725 28219725)) (.spT (.lf 23076560 23076560) (.lf 28165056 28165056)))) (.spT (.spC (.spT (.spC (.spT (.lf 11596323 11596323) (.lf 14139119 14139119)) (.spT (.lf 11575708 11575708) (.lf 14117547 14117547))) (.spC (.spT (.lf 16681915 16681915) (.lf 17801629 18097362)) (.spT (.lf 16659387 16659387) (.lf 17784261 18071311)))) (.spT (.spC (.spT (.lf 11555198 11555198) (.lf 14096090 14096090)) (.spT (.lf 11534793 11534793) (.lf 14074747 14074747))) (.spC (.spT (.lf 16636983 16636983) (.lf 17758181 18045086)) (.spT (.lf 16614702 16614702) (.lf 17740872 18027778))))) (.spC (.spT (.lf 23026427 23026427) (.lf 28111061 28111061)) (.spT (.lf 22976884 22976884) (.lf 28057729 28057729)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩) (by decide +kernel) c4_B0b_sub_98_p0 c4_B0b_sub_98_p1) c4_B0b_sub_98_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩) (by decide +kernel) c4_B0b_sub_98_p3 c4_B0b_sub_98_p4) c4_B0b_sub_98_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩) (by decide +kernel) c4_B0b_sub_98_p6 c4_B0b_sub_98_p7) c4_B0b_sub_98_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩) (by decide +kernel) c4_B0b_sub_98_p9 c4_B0b_sub_98_p10) c4_B0b_sub_98_p11)))

private theorem c4_B0b_sub_99_p0 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11514491 11514491) (.lf 14053517 14053517)) (.spT (.lf 11494292 11494292) (.lf 14032399 14032399))) (.spC (.spT (.lf 16592543 16592543) (.lf 17712364 17999630)) (.spT (.lf 16570505 16570505) (.lf 17695092 17982358)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_99_p1 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11474196 11474196) (.lf 14011391 14011391)) (.spT (.lf 11454201 11454201) (.lf 13990494 13990494))) (.spC (.spT (.lf 16548587 16548587) (.lf 17677820 17964943)) (.spT (.lf 16526788 16526788) (.lf 17652000 17939123)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_99_p2 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22927921 22927921) (.lf 28005051 28005051)) (.spT (.lf 22879531 22879531) (.lf 27953017 27953017))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_99_p3 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11434306 11434306) (.lf 13969707 13969707)) (.spT (.lf 11414512 11414512) (.lf 13949028 13949028))) (.spC (.spT (.lf 16505107 16505107) (.lf 17617511 17904988)) (.spT (.lf 16483544 16483544) (.lf 17600340 17887817)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_99_p4 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11394817 11394817) (.lf 13928457 13928457)) (.spT (.lf 11375220 11375220) (.lf 13907993 13907993))) (.spC (.spT (.lf 16462097 16462097) (.lf 17581998 17869296)) (.spT (.lf 16440766 16440766) (.lf 17556231 17843528)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_99_p5 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22831703 22831703) (.lf 27901617 27901617)) (.spT (.lf 22784431 22784431) (.lf 27850842 27850842))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_99_p6 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11355720 11355720) (.lf 13887635 13887635)) (.spT (.lf 11336318 11336318) (.lf 13867383 13867383))) (.spC (.spT (.lf 16419549 16419549) (.lf 17539219 17832949)) (.spT (.lf 16398447 16398447) (.lf 17513514 17798676)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_99_p7 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11317012 11317012) (.lf 13847235 13847235)) (.spT (.lf 11297802 11297802) (.lf 13827191 13827191))) (.spC (.spT (.lf 16377458 16377458) (.lf 17496428 17790011)) (.spT (.lf 16356581 16356581) (.lf 17479342 17764381)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_99_p8 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22737705 22737705) (.lf 27800682 27800682)) (.spT (.lf 22691518 22691518) (.lf 27751129 27751129))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_99_p9 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11278686 11278686) (.lf 13807251 13807251)) (.spT (.lf 11259665 11259665) (.lf 13787413 13787413))) (.spC (.spT (.lf 16335815 16335815) (.lf 17453774 17747629)) (.spT (.lf 16315161 16315161) (.lf 17428220 17722075)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_99_p10 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11240737 11240737) (.lf 13767676 13767676)) (.spT (.lf 11221902 11221902) (.lf 13748041 13748041))) (.spC (.spT (.lf 16294616 16294616) (.lf 17411142 17697578)) (.spT (.lf 16274180 16274180) (.lf 17394147 17680583)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_99_p11 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22645863 22645863) (.lf 27702173 27702173)) (.spT (.lf 22600730 22600730) (.lf 27653806 27653806))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_99 :
    evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11514491 11514491) (.lf 14053517 14053517)) (.spT (.lf 11494292 11494292) (.lf 14032399 14032399))) (.spC (.spT (.lf 16592543 16592543) (.lf 17712364 17999630)) (.spT (.lf 16570505 16570505) (.lf 17695092 17982358)))) (.spT (.spC (.spT (.lf 11474196 11474196) (.lf 14011391 14011391)) (.spT (.lf 11454201 11454201) (.lf 13990494 13990494))) (.spC (.spT (.lf 16548587 16548587) (.lf 17677820 17964943)) (.spT (.lf 16526788 16526788) (.lf 17652000 17939123))))) (.spC (.spT (.lf 22927921 22927921) (.lf 28005051 28005051)) (.spT (.lf 22879531 22879531) (.lf 27953017 27953017)))) (.spT (.spC (.spT (.spC (.spT (.lf 11434306 11434306) (.lf 13969707 13969707)) (.spT (.lf 11414512 11414512) (.lf 13949028 13949028))) (.spC (.spT (.lf 16505107 16505107) (.lf 17617511 17904988)) (.spT (.lf 16483544 16483544) (.lf 17600340 17887817)))) (.spT (.spC (.spT (.lf 11394817 11394817) (.lf 13928457 13928457)) (.spT (.lf 11375220 11375220) (.lf 13907993 13907993))) (.spC (.spT (.lf 16462097 16462097) (.lf 17581998 17869296)) (.spT (.lf 16440766 16440766) (.lf 17556231 17843528))))) (.spC (.spT (.lf 22831703 22831703) (.lf 27901617 27901617)) (.spT (.lf 22784431 22784431) (.lf 27850842 27850842))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11355720 11355720) (.lf 13887635 13887635)) (.spT (.lf 11336318 11336318) (.lf 13867383 13867383))) (.spC (.spT (.lf 16419549 16419549) (.lf 17539219 17832949)) (.spT (.lf 16398447 16398447) (.lf 17513514 17798676)))) (.spT (.spC (.spT (.lf 11317012 11317012) (.lf 13847235 13847235)) (.spT (.lf 11297802 11297802) (.lf 13827191 13827191))) (.spC (.spT (.lf 16377458 16377458) (.lf 17496428 17790011)) (.spT (.lf 16356581 16356581) (.lf 17479342 17764381))))) (.spC (.spT (.lf 22737705 22737705) (.lf 27800682 27800682)) (.spT (.lf 22691518 22691518) (.lf 27751129 27751129)))) (.spT (.spC (.spT (.spC (.spT (.lf 11278686 11278686) (.lf 13807251 13807251)) (.spT (.lf 11259665 11259665) (.lf 13787413 13787413))) (.spC (.spT (.lf 16335815 16335815) (.lf 17453774 17747629)) (.spT (.lf 16315161 16315161) (.lf 17428220 17722075)))) (.spT (.spC (.spT (.lf 11240737 11240737) (.lf 13767676 13767676)) (.spT (.lf 11221902 11221902) (.lf 13748041 13748041))) (.spC (.spT (.lf 16294616 16294616) (.lf 17411142 17697578)) (.spT (.lf 16274180 16274180) (.lf 17394147 17680583))))) (.spC (.spT (.lf 22645863 22645863) (.lf 27702173 27702173)) (.spT (.lf 22600730 22600730) (.lf 27653806 27653806)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩) (by decide +kernel) c4_B0b_sub_99_p0 c4_B0b_sub_99_p1) c4_B0b_sub_99_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩) (by decide +kernel) c4_B0b_sub_99_p3 c4_B0b_sub_99_p4) c4_B0b_sub_99_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩) (by decide +kernel) c4_B0b_sub_99_p6 c4_B0b_sub_99_p7) c4_B0b_sub_99_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩) (by decide +kernel) c4_B0b_sub_99_p9 c4_B0b_sub_99_p10) c4_B0b_sub_99_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12219792 12219792) (.lf 14793421 14793421)) (.spT (.lf 12195870 12195870) (.lf 14768253 14768253))) (.spC (.spT (.lf 17367051 17367051) (.lf 18501424 18794656)) (.spT (.lf 17340636 17340636) (.lf 18474335 18767567)))) (.spT (.spC (.spT (.lf 12172079 12172079) (.lf 14743227 14743227)) (.spT (.lf 12148419 12148419) (.lf 14718343 14718343))) (.spC (.spT (.lf 17314375 17314375) (.lf 18447273 18740376)) (.spT (.lf 17288267 17288267) (.lf 18420264 18713367))))) (.spC (.spT (.lf 23786335 23786335) (.lf 28932345 28932345)) (.spT (.lf 23727639 23727639) (.lf 28868708 28868708)))) (.spT (.spC (.spT (.spC (.spT (.lf 12124888 12124888) (.lf 14693600 14693600)) (.spT (.lf 12101484 12101484) (.lf 14668995 14668995))) (.spC (.spT (.lf 17262312 17262312) (.lf 18399654 18691861)) (.spT (.lf 17236506 17236506) (.lf 18372728 18664935)))) (.spT (.spC (.spT (.lf 12078208 12078208) (.lf 14644530 14644530)) (.spT (.lf 12055058 12055058) (.lf 14620201 14620201))) (.spC (.spT (.lf 17210851 17210851) (.lf 18345893 18639212)) (.spT (.lf 17185343 17185343) (.lf 18319059 18612378))))) (.spC (.spT (.lf 23669666 23669666) (.lf 28805886 28805886)) (.spT (.lf 23612405 23612405) (.lf 28743866 28743866))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12032033 12032033) (.lf 14596008 14596008)) (.spT (.lf 12009132 12009132) (.lf 14571950 14571950))) (.spC (.spT (.lf 17159983 17159983) (.lf 18292297 18585901)) (.spT (.lf 17134768 17134768) (.lf 18265554 18559158)))) (.spT (.spC (.spT (.lf 11986354 11986354) (.lf 14548026 14548026)) (.spT (.lf 11963698 11963698) (.lf 14524235 14524235))) (.spC (.spT (.lf 17109698 17109698) (.lf 18238758 18533447)) (.spT (.lf 17084771 17084771) (.lf 18220982 18515671))))) (.spC (.spT (.lf 23555845 23555845) (.lf 28682635 28682635)) (.spT (.lf 23499974 23499974) (.lf 28622180 28622180)))) (.spT (.spC (.spT (.spC (.spT (.lf 11941163 11941163) (.lf 14500575 14500575)) (.spT (.lf 11918749 11918749) (.lf 14477047 14477047))) (.spC (.spT (.lf 17059987 17059987) (.lf 18194291 18488160)) (.spT (.lf 17035344 17035344) (.lf 18167704 18461573)))) (.spT (.spC (.spT (.lf 11896453 11896453) (.lf 14453647 14453647)) (.spT (.lf 11874276 11874276) (.lf 14430377 14430377))) (.spC (.spT (.lf 17010841 17010841) (.lf 18149876 18435986)) (.spT (.lf 16986478 16986478) (.lf 18114530 18409477))))) (.spC (.spT (.lf 23444782 23444782) (.lf 28562489 28562489)) (.spT (.lf 23390258 23390258) (.lf 28503550 28503550)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11852216 11852216) (.lf 14407234 14407234)) (.spT (.lf 11830273 11830273) (.lf 14384218 14384218))) (.spC (.spT (.lf 16962252 16962252) (.lf 18094498 18388514)) (.spT (.lf 16938163 16938163) (.lf 18068070 18362086)))) (.spT (.spC (.spT (.lf 11808445 11808445) (.lf 14361327 14361327)) (.spT (.lf 11786731 11786731) (.lf 14338561 14338561))) (.spC (.spT (.lf 16914209 16914209) (.lf 18040636 18334445)) (.spT (.lf 16890391 16890391) (.lf 18023018 18316827))))) (.spC (.spT (.lf 23336390 23336390) (.lf 28445351 28445351)) (.spT (.lf 23283170 23283170) (.lf 28387880 28387880)))) (.spT (.spC (.spT (.spC (.spT (.lf 11765131 11765131) (.lf 14315918 14315918)) (.spT (.lf 11743644 11743644) (.lf 14293399 14293399))) (.spC (.spT (.lf 16866706 16866706) (.lf 17996630 18290785)) (.spT (.lf 16843153 16843153) (.lf 17970280 18264436)))) (.spT (.spC (.spT (.lf 11722269 11722269) (.lf 14271001 14271001)) (.spT (.lf 11701005 11701005) (.lf 14248724 14248724))) (.spC (.spT (.lf 16819732 16819732) (.lf 17943956 18239206)) (.spT (.lf 16796442 16796442) (.lf 17917684 18212934))))) (.spC (.spT (.lf 23230587 23230587) (.lf 28331126 28331126)) (.spT (.lf 23178630 23178630) (.lf 28275078 28275078))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11679852 11679852) (.lf 14226567 14226567)) (.spT (.lf 11658807 11658807) (.lf 14204528 14204528))) (.spC (.spT (.lf 16773281 16773281) (.lf 17897469 18192995)) (.spT (.lf 16750249 16750249) (.lf 17871264 18166790)))) (.spT (.spC (.spT (.lf 11637872 11637872) (.lf 14182608 14182608)) (.spT (.lf 11617044 11617044) (.lf 14160805 14160805))) (.spC (.spT (.lf 16727345 16727345) (.lf 17853846 18149222)) (.spT (.lf 16704567 16704567) (.lf 17827718 18123094))))) (.spC (.spT (.lf 23127291 23127291) (.lf 28219725 28219725)) (.spT (.lf 23076560 23076560) (.lf 28165056 28165056)))) (.spT (.spC (.spT (.spC (.spT (.lf 11596323 11596323) (.lf 14139119 14139119)) (.spT (.lf 11575708 11575708) (.lf 14117547 14117547))) (.spC (.spT (.lf 16681915 16681915) (.lf 17801629 18097362)) (.spT (.lf 16659387 16659387) (.lf 17784261 18071311)))) (.spT (.spC (.spT (.lf 11555198 11555198) (.lf 14096090 14096090)) (.spT (.lf 11534793 11534793) (.lf 14074747 14074747))) (.spC (.spT (.lf 16636983 16636983) (.lf 17758181 18045086)) (.spT (.lf 16614702 16614702) (.lf 17740872 18027778))))) (.spC (.spT (.lf 23026427 23026427) (.lf 28111061 28111061)) (.spT (.lf 22976884 22976884) (.lf 28057729 28057729)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11514491 11514491) (.lf 14053517 14053517)) (.spT (.lf 11494292 11494292) (.lf 14032399 14032399))) (.spC (.spT (.lf 16592543 16592543) (.lf 17712364 17999630)) (.spT (.lf 16570505 16570505) (.lf 17695092 17982358)))) (.spT (.spC (.spT (.lf 11474196 11474196) (.lf 14011391 14011391)) (.spT (.lf 11454201 11454201) (.lf 13990494 13990494))) (.spC (.spT (.lf 16548587 16548587) (.lf 17677820 17964943)) (.spT (.lf 16526788 16526788) (.lf 17652000 17939123))))) (.spC (.spT (.lf 22927921 22927921) (.lf 28005051 28005051)) (.spT (.lf 22879531 22879531) (.lf 27953017 27953017)))) (.spT (.spC (.spT (.spC (.spT (.lf 11434306 11434306) (.lf 13969707 13969707)) (.spT (.lf 11414512 11414512) (.lf 13949028 13949028))) (.spC (.spT (.lf 16505107 16505107) (.lf 17617511 17904988)) (.spT (.lf 16483544 16483544) (.lf 17600340 17887817)))) (.spT (.spC (.spT (.lf 11394817 11394817) (.lf 13928457 13928457)) (.spT (.lf 11375220 11375220) (.lf 13907993 13907993))) (.spC (.spT (.lf 16462097 16462097) (.lf 17581998 17869296)) (.spT (.lf 16440766 16440766) (.lf 17556231 17843528))))) (.spC (.spT (.lf 22831703 22831703) (.lf 27901617 27901617)) (.spT (.lf 22784431 22784431) (.lf 27850842 27850842))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11355720 11355720) (.lf 13887635 13887635)) (.spT (.lf 11336318 11336318) (.lf 13867383 13867383))) (.spC (.spT (.lf 16419549 16419549) (.lf 17539219 17832949)) (.spT (.lf 16398447 16398447) (.lf 17513514 17798676)))) (.spT (.spC (.spT (.lf 11317012 11317012) (.lf 13847235 13847235)) (.spT (.lf 11297802 11297802) (.lf 13827191 13827191))) (.spC (.spT (.lf 16377458 16377458) (.lf 17496428 17790011)) (.spT (.lf 16356581 16356581) (.lf 17479342 17764381))))) (.spC (.spT (.lf 22737705 22737705) (.lf 27800682 27800682)) (.spT (.lf 22691518 22691518) (.lf 27751129 27751129)))) (.spT (.spC (.spT (.spC (.spT (.lf 11278686 11278686) (.lf 13807251 13807251)) (.spT (.lf 11259665 11259665) (.lf 13787413 13787413))) (.spC (.spT (.lf 16335815 16335815) (.lf 17453774 17747629)) (.spT (.lf 16315161 16315161) (.lf 17428220 17722075)))) (.spT (.spC (.spT (.lf 11240737 11240737) (.lf 13767676 13767676)) (.spT (.lf 11221902 11221902) (.lf 13748041 13748041))) (.spC (.spT (.lf 16294616 16294616) (.lf 17411142 17697578)) (.spT (.lf 16274180 16274180) (.lf 17394147 17680583))))) (.spC (.spT (.lf 22645863 22645863) (.lf 27702173 27702173)) (.spT (.lf 22600730 22600730) (.lf 27653806 27653806)))))) = true) :=
  ⟨c4_B0b_sub_97, c4_B0b_sub_98, c4_B0b_sub_99⟩
