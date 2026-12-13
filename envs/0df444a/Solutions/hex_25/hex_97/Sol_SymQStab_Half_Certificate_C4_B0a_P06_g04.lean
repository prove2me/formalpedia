-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P06_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:45:42.343365+00:00
-- url     : https://prove2.me/submissions/9dea0ddf-e8e5-4764-ae40-fb6969b30fc1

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

private theorem c4_B0a_sub_104_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11461573 11461573) (.lf 13988930 13988930)) (.spT (.lf 11441467 11441467) (.lf 13967909 13967909))) (.spC (.spT (.lf 16516287 16516287) (.lf 17722424 17829271)) (.spT (.lf 16494350 16494350) (.lf 17696426 17803273)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_104_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11421463 11421463) (.lf 13946998 13946998)) (.spT (.lf 11401560 11401560) (.lf 13926197 13926197))) (.spC (.spT (.lf 16472533 16472533) (.lf 17679220 17786016)) (.spT (.lf 16450834 16450834) (.lf 17661938 17768734)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_104_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22822549 22822549) (.lf 27876346 27876346)) (.spT (.lf 22774381 22774381) (.lf 27824551 27824551))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_104_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11381757 11381757) (.lf 13905505 13905505)) (.spT (.lf 11362053 11362053) (.lf 13884921 13884921))) (.spC (.spT (.lf 16429253 16429253) (.lf 17636079 17743025)) (.spT (.lf 16407789 16407789) (.lf 17618839 17725786)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_104_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11342448 11342448) (.lf 13864444 13864444)) (.spT (.lf 11322941 11322941) (.lf 13844074 13844074))) (.spC (.spT (.lf 16386440 16386440) (.lf 17594176 17708489)) (.spT (.lf 16365207 16365207) (.lf 17577045 17682791)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_104_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22726773 22726773) (.lf 27773387 27773387)) (.spT (.lf 22679718 22679718) (.lf 27722845 27722845))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_104_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11303532 11303532) (.lf 13823810 13823810)) (.spT (.lf 11284219 11284219) (.lf 13803651 13803651))) (.spC (.spT (.lf 16344089 16344089) (.lf 17545670 17660067)) (.spT (.lf 16323083 16323083) (.lf 17528586 17634441)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_104_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11265001 11265001) (.lf 13783596 13783596)) (.spT (.lf 11245879 11245879) (.lf 13763644 13763644))) (.spC (.spT (.lf 16302190 16302190) (.lf 17510269 17617220)) (.spT (.lf 16281409 16281409) (.lf 17484631 17591583)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_104_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22633207 22633207) (.lf 27672916 27672916)) (.spT (.lf 22587233 22587233) (.lf 27623590 27623590))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_104_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11226852 11226852) (.lf 13743795 13743795)) (.spT (.lf 11207918 11207918) (.lf 13724049 13724049))) (.spC (.spT (.lf 16260739 16260739) (.lf 17464706 17571785)) (.spT (.lf 16240180 16240180) (.lf 17447659 17554738)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_104_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11189077 11189077) (.lf 13704403 13704403)) (.spT (.lf 11170328 11170328) (.lf 13684858 13684858))) (.spC (.spT (.lf 16219729 16219729) (.lf 17422151 17529188)) (.spT (.lf 16199387 16199387) (.lf 17405146 17512183)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_104_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22541787 22541787) (.lf 27574860 27574860)) (.spT (.lf 22496861 22496861) (.lf 27526715 27526715))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_104 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11461573 11461573) (.lf 13988930 13988930)) (.spT (.lf 11441467 11441467) (.lf 13967909 13967909))) (.spC (.spT (.lf 16516287 16516287) (.lf 17722424 17829271)) (.spT (.lf 16494350 16494350) (.lf 17696426 17803273)))) (.spT (.spC (.spT (.lf 11421463 11421463) (.lf 13946998 13946998)) (.spT (.lf 11401560 11401560) (.lf 13926197 13926197))) (.spC (.spT (.lf 16472533 16472533) (.lf 17679220 17786016)) (.spT (.lf 16450834 16450834) (.lf 17661938 17768734))))) (.spC (.spT (.lf 22822549 22822549) (.lf 27876346 27876346)) (.spT (.lf 22774381 22774381) (.lf 27824551 27824551)))) (.spT (.spC (.spT (.spC (.spT (.lf 11381757 11381757) (.lf 13905505 13905505)) (.spT (.lf 11362053 11362053) (.lf 13884921 13884921))) (.spC (.spT (.lf 16429253 16429253) (.lf 17636079 17743025)) (.spT (.lf 16407789 16407789) (.lf 17618839 17725786)))) (.spT (.spC (.spT (.lf 11342448 11342448) (.lf 13864444 13864444)) (.spT (.lf 11322941 11322941) (.lf 13844074 13844074))) (.spC (.spT (.lf 16386440 16386440) (.lf 17594176 17708489)) (.spT (.lf 16365207 16365207) (.lf 17577045 17682791))))) (.spC (.spT (.lf 22726773 22726773) (.lf 27773387 27773387)) (.spT (.lf 22679718 22679718) (.lf 27722845 27722845))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11303532 11303532) (.lf 13823810 13823810)) (.spT (.lf 11284219 11284219) (.lf 13803651 13803651))) (.spC (.spT (.lf 16344089 16344089) (.lf 17545670 17660067)) (.spT (.lf 16323083 16323083) (.lf 17528586 17634441)))) (.spT (.spC (.spT (.lf 11265001 11265001) (.lf 13783596 13783596)) (.spT (.lf 11245879 11245879) (.lf 13763644 13763644))) (.spC (.spT (.lf 16302190 16302190) (.lf 17510269 17617220)) (.spT (.lf 16281409 16281409) (.lf 17484631 17591583))))) (.spC (.spT (.lf 22633207 22633207) (.lf 27672916 27672916)) (.spT (.lf 22587233 22587233) (.lf 27623590 27623590)))) (.spT (.spC (.spT (.spC (.spT (.lf 11226852 11226852) (.lf 13743795 13743795)) (.spT (.lf 11207918 11207918) (.lf 13724049 13724049))) (.spC (.spT (.lf 16260739 16260739) (.lf 17464706 17571785)) (.spT (.lf 16240180 16240180) (.lf 17447659 17554738)))) (.spT (.spC (.spT (.lf 11189077 11189077) (.lf 13704403 13704403)) (.spT (.lf 11170328 11170328) (.lf 13684858 13684858))) (.spC (.spT (.lf 16219729 16219729) (.lf 17422151 17529188)) (.spT (.lf 16199387 16199387) (.lf 17405146 17512183))))) (.spC (.spT (.lf 22541787 22541787) (.lf 27574860 27574860)) (.spT (.lf 22496861 22496861) (.lf 27526715 27526715)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩) (by decide +kernel) c4_B0a_sub_104_p0 c4_B0a_sub_104_p1) c4_B0a_sub_104_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩) (by decide +kernel) c4_B0a_sub_104_p3 c4_B0a_sub_104_p4) c4_B0a_sub_104_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩) (by decide +kernel) c4_B0a_sub_104_p6 c4_B0a_sub_104_p7) c4_B0a_sub_104_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩) (by decide +kernel) c4_B0a_sub_104_p9 c4_B0a_sub_104_p10) c4_B0a_sub_104_p11)))

private theorem c4_B0a_sub_105_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11151671 11151671) (.lf 13665412 13665412)) (.spT (.lf 11133106 11133106) (.lf 13646066 13646066))) (.spC (.spT (.lf 16179153 16179153) (.lf 17379722 17486880)) (.spT (.lf 16159026 16159026) (.lf 17362767 17469924)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_105_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11114630 11114630) (.lf 13626818 13626818)) (.spT (.lf 11096245 11096245) (.lf 13607667 13607667))) (.spC (.spT (.lf 16139005 16139005) (.lf 17337333 17444449)) (.spT (.lf 16119089 16119089) (.lf 17320418 17427535)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_105_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22452449 22452449) (.lf 27479148 27479148)) (.spT (.lf 22408543 22408543) (.lf 27432151 27432151))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_105_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11077948 11077948) (.lf 13588614 13588614)) (.spT (.lf 11059741 11059741) (.lf 13569656 13569656))) (.spC (.spT (.lf 16099279 16099279) (.lf 17303479 17410716)) (.spT (.lf 16079572 16079572) (.lf 17278182 17385419)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_105_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11041620 11041620) (.lf 13550794 13550794)) (.spT (.lf 11023588 11023588) (.lf 13532027 13532027))) (.spC (.spT (.lf 16059968 16059968) (.lf 17256395 17367150)) (.spT (.lf 16040467 16040467) (.lf 17239543 17350298)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_105_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22365136 22365136) (.lf 27385715 27385715)) (.spT (.lf 22322220 22322220) (.lf 27339832 27339832))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_105_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11005641 11005641) (.lf 13513355 13513355)) (.spT (.lf 10987781 10987781) (.lf 13494775 13494775))) (.spC (.spT (.lf 16021068 16021068) (.lf 17219829 17330681)) (.spT (.lf 16001770 16001770) (.lf 17203021 17313873)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_105_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10970006 10970006) (.lf 13476289 13476289)) (.spT (.lf 10952316 10952316) (.lf 13457895 13457895))) (.spC (.spT (.lf 15982572 15982572) (.lf 17177850 17288652)) (.spT (.lf 15963474 15963474) (.lf 17161083 17271885)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_105_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22279788 22279788) (.lf 27294494 27294494)) (.spT (.lf 22237835 22237835) (.lf 27249694 27249694))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_105_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10934711 10934711) (.lf 13439592 13439592)) (.spT (.lf 10917188 10917188) (.lf 13421381 13421381))) (.spC (.spT (.lf 15944474 15944474) (.lf 17139421 17253899)) (.spT (.lf 15925573 15925573) (.lf 17122667 17228768)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_105_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10899749 10899749) (.lf 13403259 13403259)) (.spT (.lf 10882393 10882393) (.lf 13385228 13385228))) (.spC (.spT (.lf 15906770 15906770) (.lf 17105962 17209567)) (.spT (.lf 15888063 15888063) (.lf 17089257 17192862)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_105_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22196352 22196352) (.lf 27205424 27205424)) (.spT (.lf 22155334 22155334) (.lf 27161677 27161677))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_105 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11151671 11151671) (.lf 13665412 13665412)) (.spT (.lf 11133106 11133106) (.lf 13646066 13646066))) (.spC (.spT (.lf 16179153 16179153) (.lf 17379722 17486880)) (.spT (.lf 16159026 16159026) (.lf 17362767 17469924)))) (.spT (.spC (.spT (.lf 11114630 11114630) (.lf 13626818 13626818)) (.spT (.lf 11096245 11096245) (.lf 13607667 13607667))) (.spC (.spT (.lf 16139005 16139005) (.lf 17337333 17444449)) (.spT (.lf 16119089 16119089) (.lf 17320418 17427535))))) (.spC (.spT (.lf 22452449 22452449) (.lf 27479148 27479148)) (.spT (.lf 22408543 22408543) (.lf 27432151 27432151)))) (.spT (.spC (.spT (.spC (.spT (.lf 11077948 11077948) (.lf 13588614 13588614)) (.spT (.lf 11059741 11059741) (.lf 13569656 13569656))) (.spC (.spT (.lf 16099279 16099279) (.lf 17303479 17410716)) (.spT (.lf 16079572 16079572) (.lf 17278182 17385419)))) (.spT (.spC (.spT (.lf 11041620 11041620) (.lf 13550794 13550794)) (.spT (.lf 11023588 11023588) (.lf 13532027 13532027))) (.spC (.spT (.lf 16059968 16059968) (.lf 17256395 17367150)) (.spT (.lf 16040467 16040467) (.lf 17239543 17350298))))) (.spC (.spT (.lf 22365136 22365136) (.lf 27385715 27385715)) (.spT (.lf 22322220 22322220) (.lf 27339832 27339832))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11005641 11005641) (.lf 13513355 13513355)) (.spT (.lf 10987781 10987781) (.lf 13494775 13494775))) (.spC (.spT (.lf 16021068 16021068) (.lf 17219829 17330681)) (.spT (.lf 16001770 16001770) (.lf 17203021 17313873)))) (.spT (.spC (.spT (.lf 10970006 10970006) (.lf 13476289 13476289)) (.spT (.lf 10952316 10952316) (.lf 13457895 13457895))) (.spC (.spT (.lf 15982572 15982572) (.lf 17177850 17288652)) (.spT (.lf 15963474 15963474) (.lf 17161083 17271885))))) (.spC (.spT (.lf 22279788 22279788) (.lf 27294494 27294494)) (.spT (.lf 22237835 22237835) (.lf 27249694 27249694)))) (.spT (.spC (.spT (.spC (.spT (.lf 10934711 10934711) (.lf 13439592 13439592)) (.spT (.lf 10917188 10917188) (.lf 13421381 13421381))) (.spC (.spT (.lf 15944474 15944474) (.lf 17139421 17253899)) (.spT (.lf 15925573 15925573) (.lf 17122667 17228768)))) (.spT (.spC (.spT (.lf 10899749 10899749) (.lf 13403259 13403259)) (.spT (.lf 10882393 10882393) (.lf 13385228 13385228))) (.spC (.spT (.lf 15906770 15906770) (.lf 17105962 17209567)) (.spT (.lf 15888063 15888063) (.lf 17089257 17192862))))) (.spC (.spT (.lf 22196352 22196352) (.lf 27205424 27205424)) (.spT (.lf 22155334 22155334) (.lf 27161677 27161677)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩) (by decide +kernel) c4_B0a_sub_105_p0 c4_B0a_sub_105_p1) c4_B0a_sub_105_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩) (by decide +kernel) c4_B0a_sub_105_p3 c4_B0a_sub_105_p4) c4_B0a_sub_105_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩) (by decide +kernel) c4_B0a_sub_105_p6 c4_B0a_sub_105_p7) c4_B0a_sub_105_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩) (by decide +kernel) c4_B0a_sub_105_p9 c4_B0a_sub_105_p10) c4_B0a_sub_105_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11461573 11461573) (.lf 13988930 13988930)) (.spT (.lf 11441467 11441467) (.lf 13967909 13967909))) (.spC (.spT (.lf 16516287 16516287) (.lf 17722424 17829271)) (.spT (.lf 16494350 16494350) (.lf 17696426 17803273)))) (.spT (.spC (.spT (.lf 11421463 11421463) (.lf 13946998 13946998)) (.spT (.lf 11401560 11401560) (.lf 13926197 13926197))) (.spC (.spT (.lf 16472533 16472533) (.lf 17679220 17786016)) (.spT (.lf 16450834 16450834) (.lf 17661938 17768734))))) (.spC (.spT (.lf 22822549 22822549) (.lf 27876346 27876346)) (.spT (.lf 22774381 22774381) (.lf 27824551 27824551)))) (.spT (.spC (.spT (.spC (.spT (.lf 11381757 11381757) (.lf 13905505 13905505)) (.spT (.lf 11362053 11362053) (.lf 13884921 13884921))) (.spC (.spT (.lf 16429253 16429253) (.lf 17636079 17743025)) (.spT (.lf 16407789 16407789) (.lf 17618839 17725786)))) (.spT (.spC (.spT (.lf 11342448 11342448) (.lf 13864444 13864444)) (.spT (.lf 11322941 11322941) (.lf 13844074 13844074))) (.spC (.spT (.lf 16386440 16386440) (.lf 17594176 17708489)) (.spT (.lf 16365207 16365207) (.lf 17577045 17682791))))) (.spC (.spT (.lf 22726773 22726773) (.lf 27773387 27773387)) (.spT (.lf 22679718 22679718) (.lf 27722845 27722845))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11303532 11303532) (.lf 13823810 13823810)) (.spT (.lf 11284219 11284219) (.lf 13803651 13803651))) (.spC (.spT (.lf 16344089 16344089) (.lf 17545670 17660067)) (.spT (.lf 16323083 16323083) (.lf 17528586 17634441)))) (.spT (.spC (.spT (.lf 11265001 11265001) (.lf 13783596 13783596)) (.spT (.lf 11245879 11245879) (.lf 13763644 13763644))) (.spC (.spT (.lf 16302190 16302190) (.lf 17510269 17617220)) (.spT (.lf 16281409 16281409) (.lf 17484631 17591583))))) (.spC (.spT (.lf 22633207 22633207) (.lf 27672916 27672916)) (.spT (.lf 22587233 22587233) (.lf 27623590 27623590)))) (.spT (.spC (.spT (.spC (.spT (.lf 11226852 11226852) (.lf 13743795 13743795)) (.spT (.lf 11207918 11207918) (.lf 13724049 13724049))) (.spC (.spT (.lf 16260739 16260739) (.lf 17464706 17571785)) (.spT (.lf 16240180 16240180) (.lf 17447659 17554738)))) (.spT (.spC (.spT (.lf 11189077 11189077) (.lf 13704403 13704403)) (.spT (.lf 11170328 11170328) (.lf 13684858 13684858))) (.spC (.spT (.lf 16219729 16219729) (.lf 17422151 17529188)) (.spT (.lf 16199387 16199387) (.lf 17405146 17512183))))) (.spC (.spT (.lf 22541787 22541787) (.lf 27574860 27574860)) (.spT (.lf 22496861 22496861) (.lf 27526715 27526715)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11151671 11151671) (.lf 13665412 13665412)) (.spT (.lf 11133106 11133106) (.lf 13646066 13646066))) (.spC (.spT (.lf 16179153 16179153) (.lf 17379722 17486880)) (.spT (.lf 16159026 16159026) (.lf 17362767 17469924)))) (.spT (.spC (.spT (.lf 11114630 11114630) (.lf 13626818 13626818)) (.spT (.lf 11096245 11096245) (.lf 13607667 13607667))) (.spC (.spT (.lf 16139005 16139005) (.lf 17337333 17444449)) (.spT (.lf 16119089 16119089) (.lf 17320418 17427535))))) (.spC (.spT (.lf 22452449 22452449) (.lf 27479148 27479148)) (.spT (.lf 22408543 22408543) (.lf 27432151 27432151)))) (.spT (.spC (.spT (.spC (.spT (.lf 11077948 11077948) (.lf 13588614 13588614)) (.spT (.lf 11059741 11059741) (.lf 13569656 13569656))) (.spC (.spT (.lf 16099279 16099279) (.lf 17303479 17410716)) (.spT (.lf 16079572 16079572) (.lf 17278182 17385419)))) (.spT (.spC (.spT (.lf 11041620 11041620) (.lf 13550794 13550794)) (.spT (.lf 11023588 11023588) (.lf 13532027 13532027))) (.spC (.spT (.lf 16059968 16059968) (.lf 17256395 17367150)) (.spT (.lf 16040467 16040467) (.lf 17239543 17350298))))) (.spC (.spT (.lf 22365136 22365136) (.lf 27385715 27385715)) (.spT (.lf 22322220 22322220) (.lf 27339832 27339832))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11005641 11005641) (.lf 13513355 13513355)) (.spT (.lf 10987781 10987781) (.lf 13494775 13494775))) (.spC (.spT (.lf 16021068 16021068) (.lf 17219829 17330681)) (.spT (.lf 16001770 16001770) (.lf 17203021 17313873)))) (.spT (.spC (.spT (.lf 10970006 10970006) (.lf 13476289 13476289)) (.spT (.lf 10952316 10952316) (.lf 13457895 13457895))) (.spC (.spT (.lf 15982572 15982572) (.lf 17177850 17288652)) (.spT (.lf 15963474 15963474) (.lf 17161083 17271885))))) (.spC (.spT (.lf 22279788 22279788) (.lf 27294494 27294494)) (.spT (.lf 22237835 22237835) (.lf 27249694 27249694)))) (.spT (.spC (.spT (.spC (.spT (.lf 10934711 10934711) (.lf 13439592 13439592)) (.spT (.lf 10917188 10917188) (.lf 13421381 13421381))) (.spC (.spT (.lf 15944474 15944474) (.lf 17139421 17253899)) (.spT (.lf 15925573 15925573) (.lf 17122667 17228768)))) (.spT (.spC (.spT (.lf 10899749 10899749) (.lf 13403259 13403259)) (.spT (.lf 10882393 10882393) (.lf 13385228 13385228))) (.spC (.spT (.lf 15906770 15906770) (.lf 17105962 17209567)) (.spT (.lf 15888063 15888063) (.lf 17089257 17192862))))) (.spC (.spT (.lf 22196352 22196352) (.lf 27205424 27205424)) (.spT (.lf 22155334 22155334) (.lf 27161677 27161677)))))) = true) :=
  ⟨c4_B0a_sub_104, c4_B0a_sub_105⟩
