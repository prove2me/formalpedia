-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P11_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:23:08.610015+00:00
-- url     : https://prove2.me/submissions/6b3d5382-759d-46d8-9160-904b76dcd093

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

private theorem c4_B0b_sub_185_p0 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15420451 15420451) (.lf 16789956 16911946)) (.spT (.lf 15410096 15410096) (.lf 16781754 16895541))) (.lf 22592540 22592540)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_185_p1 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15399783 15399783) (.lf 16765398 16887411)) (.spT (.lf 15389513 15389513) (.lf 16765398 16879217))) (.lf 22562311 22562311)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_185_p2 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28334357 28334357) (.lf 31079540 31329079)) (.spT (.lf 28296446 28296446) (.lf 31034013 31283552))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_185_p3 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15379287 15379287) (.lf 16749025 16871215)) (.spT (.lf 15369102 15369102) (.lf 16740843 16854850))) (.lf 22532334 22532334)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_185_p4 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15358961 15358961) (.lf 16724526 16843866)) (.spT (.lf 15348861 15348861) (.lf 16708178 16827517))) (.lf 22502607 22502607)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_185_p5 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩ ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28258851 28258851) (.lf 30988635 31238062)) (.spT (.lf 28221568 28221568) (.lf 30943219 31192647))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_185_p6 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15338804 15338804) (.lf 16699988 16822344)) (.spT (.lf 15328788 15328788) (.lf 16691829 16806028))) (.lf 22473127 22473127)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_185_p7 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15318815 15318815) (.lf 16691861 16806092)) (.spT (.lf 15308883 15308883) (.lf 16675561 16789791))) (.lf 22443893 22443893)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_185_p8 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩ ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28184596 28184596) (.lf 30893917 31147081)) (.spT (.lf 28147932 28147932) (.lf 30878847 31116941))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_185_p9 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15298993 15298993) (.lf 16660634 16775951)) (.spT (.lf 15289144 15289144) (.lf 16644348 16767808))) (.lf 22414902 22414902)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_185_p10 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15279336 15279336) (.lf 16644348 16759701)) (.spT (.lf 15269569 15269569) (.lf 16636216 16743439))) (.lf 22386154 22386154)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_185_p11 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28111574 28111574) (.lf 30822553 31077229)) (.spT (.lf 28075519 28075519) (.lf 30792424 31032034))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_185 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15420451 15420451) (.lf 16789956 16911946)) (.spT (.lf 15410096 15410096) (.lf 16781754 16895541))) (.lf 22592540 22592540)) (.spT (.spC (.spT (.lf 15399783 15399783) (.lf 16765398 16887411)) (.spT (.lf 15389513 15389513) (.lf 16765398 16879217))) (.lf 22562311 22562311))) (.spC (.spT (.lf 28334357 28334357) (.lf 31079540 31329079)) (.spT (.lf 28296446 28296446) (.lf 31034013 31283552)))) (.spT (.spC (.spT (.spC (.spT (.lf 15379287 15379287) (.lf 16749025 16871215)) (.spT (.lf 15369102 15369102) (.lf 16740843 16854850))) (.lf 22532334 22532334)) (.spT (.spC (.spT (.lf 15358961 15358961) (.lf 16724526 16843866)) (.spT (.lf 15348861 15348861) (.lf 16708178 16827517))) (.lf 22502607 22502607))) (.spC (.spT (.lf 28258851 28258851) (.lf 30988635 31238062)) (.spT (.lf 28221568 28221568) (.lf 30943219 31192647))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15338804 15338804) (.lf 16699988 16822344)) (.spT (.lf 15328788 15328788) (.lf 16691829 16806028))) (.lf 22473127 22473127)) (.spT (.spC (.spT (.lf 15318815 15318815) (.lf 16691861 16806092)) (.spT (.lf 15308883 15308883) (.lf 16675561 16789791))) (.lf 22443893 22443893))) (.spC (.spT (.lf 28184596 28184596) (.lf 30893917 31147081)) (.spT (.lf 28147932 28147932) (.lf 30878847 31116941)))) (.spT (.spC (.spT (.spC (.spT (.lf 15298993 15298993) (.lf 16660634 16775951)) (.spT (.lf 15289144 15289144) (.lf 16644348 16767808))) (.lf 22414902 22414902)) (.spT (.spC (.spT (.lf 15279336 15279336) (.lf 16644348 16759701)) (.spT (.lf 15269569 15269569) (.lf 16636216 16743439))) (.lf 22386154 22386154))) (.spC (.spT (.lf 28111574 28111574) (.lf 30822553 31077229)) (.spT (.lf 28075519 28075519) (.lf 30792424 31032034)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232734701897884395030741778432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232579959392973722496379387904, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232502588140518386229198192640, 0, true⟩) (by decide +kernel) c4_B0b_sub_185_p0 c4_B0b_sub_185_p1) c4_B0b_sub_185_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232657330645429058763560583168, 0, true⟩) (by decide +kernel) c4_B0b_sub_185_p3 c4_B0b_sub_185_p4) c4_B0b_sub_185_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232889444402795067565104168960, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232812073150339731297922973696, 0, true⟩) (by decide +kernel) c4_B0b_sub_185_p6 c4_B0b_sub_185_p7) c4_B0b_sub_185_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232966815655250403832285364224, 0, true⟩) (by decide +kernel) c4_B0b_sub_185_p9 c4_B0b_sub_185_p10) c4_B0b_sub_185_p11)))

private theorem c4_B0b_sub_186_p0 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15259844 15259844) (.lf 16618357 16732599)) (.spT (.lf 15250159 15250159) (.lf 16602112 16716354))) (.lf 22357646 22357646)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_186_p1 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15240514 15240514) (.lf 16594073 16719317)) (.spT (.lf 15230910 15230910) (.lf 16594073 16703096))) (.lf 22329376 22329376)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_186_p2 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 28039765 28039765) (.lf 30746918 30986352)) (.spT (.lf 28004311 28004311) (.lf 30716878 30956311))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_186_p3 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15221347 15221347) (.lf 16579218 16694861)) (.spT (.lf 15211823 15211823) (.lf 16571119 16678662))) (.lf 22301343 22301343)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_186_p4 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15202340 15202340) (.lf 16554921 16667742)) (.spT (.lf 15192896 15192896) (.lf 16554921 16667742))) (.lf 22273545 22273545)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_186_p5 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩ ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27969154 27969154) (.lf 30671933 30911249)) (.spT (.lf 27934291 27934291) (.lf 30641951 30866276))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_186_p6 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15183492 15183492) (.lf 16537449 16653508)) (.spT (.lf 15174128 15174128) (.lf 16537449 16637342))) (.lf 22245980 22245980)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_186_p7 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15164803 15164803) (.lf 16513283 16627883)) (.spT (.lf 15155517 15155517) (.lf 16513283 16619812))) (.lf 22218647 22218647)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_186_p8 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩ ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27899721 27899721) (.lf 30597226 30836366)) (.spT (.lf 27865441 27865441) (.lf 30567331 30791524))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_186_p9 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15146271 15146271) (.lf 16498502 16610331)) (.spT (.lf 15137063 15137063) (.lf 16482374 16594204))) (.lf 22191544 22191544)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_186_p10 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15127895 15127895) (.lf 16474322 16584723)) (.spT (.lf 15118765 15118765) (.lf 16474322 16584723))) (.lf 22164670 22164670)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_186_p11 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27831450 27831450) (.lf 30537524 30764373)) (.spT (.lf 27797745 27797745) (.lf 30492769 30719619))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_186 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15259844 15259844) (.lf 16618357 16732599)) (.spT (.lf 15250159 15250159) (.lf 16602112 16716354))) (.lf 22357646 22357646)) (.spT (.spC (.spT (.lf 15240514 15240514) (.lf 16594073 16719317)) (.spT (.lf 15230910 15230910) (.lf 16594073 16703096))) (.lf 22329376 22329376))) (.spC (.spT (.lf 28039765 28039765) (.lf 30746918 30986352)) (.spT (.lf 28004311 28004311) (.lf 30716878 30956311)))) (.spT (.spC (.spT (.spC (.spT (.lf 15221347 15221347) (.lf 16579218 16694861)) (.spT (.lf 15211823 15211823) (.lf 16571119 16678662))) (.lf 22301343 22301343)) (.spT (.spC (.spT (.lf 15202340 15202340) (.lf 16554921 16667742)) (.spT (.lf 15192896 15192896) (.lf 16554921 16667742))) (.lf 22273545 22273545))) (.spC (.spT (.lf 27969154 27969154) (.lf 30671933 30911249)) (.spT (.lf 27934291 27934291) (.lf 30641951 30866276))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15183492 15183492) (.lf 16537449 16653508)) (.spT (.lf 15174128 15174128) (.lf 16537449 16637342))) (.lf 22245980 22245980)) (.spT (.spC (.spT (.lf 15164803 15164803) (.lf 16513283 16627883)) (.spT (.lf 15155517 15155517) (.lf 16513283 16619812))) (.lf 22218647 22218647))) (.spC (.spT (.lf 27899721 27899721) (.lf 30597226 30836366)) (.spT (.lf 27865441 27865441) (.lf 30567331 30791524)))) (.spT (.spC (.spT (.spC (.spT (.lf 15146271 15146271) (.lf 16498502 16610331)) (.spT (.lf 15137063 15137063) (.lf 16482374 16594204))) (.lf 22191544 22191544)) (.spT (.spC (.spT (.lf 15127895 15127895) (.lf 16474322 16584723)) (.spT (.lf 15118765 15118765) (.lf 16474322 16584723))) (.lf 22164670 22164670))) (.spC (.spT (.lf 27831450 27831450) (.lf 30537524 30764373)) (.spT (.lf 27797745 27797745) (.lf 30492769 30719619)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233353671917527085168191340544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233198929412616412633828950016, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233121558160161076366647754752, 0, true⟩) (by decide +kernel) c4_B0b_sub_186_p0 c4_B0b_sub_186_p1) c4_B0b_sub_186_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233276300665071748901010145280, 0, true⟩) (by decide +kernel) c4_B0b_sub_186_p3 c4_B0b_sub_186_p4) c4_B0b_sub_186_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233508414422437757702553731072, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233431043169982421435372535808, 0, true⟩) (by decide +kernel) c4_B0b_sub_186_p6 c4_B0b_sub_186_p7) c4_B0b_sub_186_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233585785674893093969734926336, 0, true⟩) (by decide +kernel) c4_B0b_sub_186_p9 c4_B0b_sub_186_p10) c4_B0b_sub_186_p11)))

private theorem c4_B0b_sub_187_p0 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15109674 15109674) (.lf 16457794 16573683)) (.spT (.lf 15100621 15100621) (.lf 16441706 16557596))) (.lf 22138022 22138022)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_187_p1 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15091607 15091607) (.lf 16433744 16548181)) (.spT (.lf 15082631 15082631) (.lf 16425712 16540149))) (.lf 22111599 22111599)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_187_p2 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27764325 27764325) (.lf 30445917 30673305)) (.spT (.lf 27731187 27731187) (.lf 30416214 30643602))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_187_p3 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15073693 15073693) (.lf 16419050 16530736)) (.spT (.lf 15064793 15064793) (.lf 16403000 16514686))) (.lf 22085400 22085400)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_187_p4 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15055930 15055930) (.lf 16403000 16506697)) (.spT (.lf 15047106 15047106) (.lf 16394987 16506697))) (.lf 22059422 22059422)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_187_p5 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩ ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27698329 27698329) (.lf 30375617 30601770)) (.spT (.lf 27665750 27665750) (.lf 30345925 30572077))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_187_p6 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15038318 15038318) (.lf 16385661 16492449)) (.spT (.lf 15029569 15029569) (.lf 16377657 16484444))) (.lf 22033666 22033666)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_187_p7 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15020856 15020856) (.lf 16361694 16468497)) (.spT (.lf 15012181 15012181) (.lf 16345700 16452503))) (.lf 22008128 22008128)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_187_p8 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩ ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27633447 27633447) (.lf 30316348 30539608)) (.spT (.lf 27601419 27601419) (.lf 30271917 30495178))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_187_p9 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15003543 15003543) (.lf 16347048 16448280)) (.spT (.lf 14994941 14994941) (.lf 16339062 16448280))) (.lf 21982807 21982807)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_187_p10 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14986377 14986377) (.lf 16323090 16432323)) (.spT (.lf 14977849 14977849) (.lf 16323090 16416367))) (.lf 21957703 21957703)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_187_p11 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27569663 27569663) (.lf 30242413 30456242)) (.spT (.lf 27538179 27538179) (.lf 30212850 30426680))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_187 :
    evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15109674 15109674) (.lf 16457794 16573683)) (.spT (.lf 15100621 15100621) (.lf 16441706 16557596))) (.lf 22138022 22138022)) (.spT (.spC (.spT (.lf 15091607 15091607) (.lf 16433744 16548181)) (.spT (.lf 15082631 15082631) (.lf 16425712 16540149))) (.lf 22111599 22111599))) (.spC (.spT (.lf 27764325 27764325) (.lf 30445917 30673305)) (.spT (.lf 27731187 27731187) (.lf 30416214 30643602)))) (.spT (.spC (.spT (.spC (.spT (.lf 15073693 15073693) (.lf 16419050 16530736)) (.spT (.lf 15064793 15064793) (.lf 16403000 16514686))) (.lf 22085400 22085400)) (.spT (.spC (.spT (.lf 15055930 15055930) (.lf 16403000 16506697)) (.spT (.lf 15047106 15047106) (.lf 16394987 16506697))) (.lf 22059422 22059422))) (.spC (.spT (.lf 27698329 27698329) (.lf 30375617 30601770)) (.spT (.lf 27665750 27665750) (.lf 30345925 30572077))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15038318 15038318) (.lf 16385661 16492449)) (.spT (.lf 15029569 15029569) (.lf 16377657 16484444))) (.lf 22033666 22033666)) (.spT (.spC (.spT (.lf 15020856 15020856) (.lf 16361694 16468497)) (.spT (.lf 15012181 15012181) (.lf 16345700 16452503))) (.lf 22008128 22008128))) (.spC (.spT (.lf 27633447 27633447) (.lf 30316348 30539608)) (.spT (.lf 27601419 27601419) (.lf 30271917 30495178)))) (.spT (.spC (.spT (.spC (.spT (.lf 15003543 15003543) (.lf 16347048 16448280)) (.spT (.lf 14994941 14994941) (.lf 16339062 16448280))) (.lf 21982807 21982807)) (.spT (.spC (.spT (.lf 14986377 14986377) (.lf 16323090 16432323)) (.spT (.lf 14977849 14977849) (.lf 16323090 16416367))) (.lf 21957703 21957703))) (.spC (.spT (.lf 27569663 27569663) (.lf 30242413 30456242)) (.spT (.lf 27538179 27538179) (.lf 30212850 30426680)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233972641937169775305640902656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233817899432259102771278512128, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233740528179803766504097316864, 0, true⟩) (by decide +kernel) c4_B0b_sub_187_p0 c4_B0b_sub_187_p1) c4_B0b_sub_187_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233895270684714439038459707392, 0, true⟩) (by decide +kernel) c4_B0b_sub_187_p3 c4_B0b_sub_187_p4) c4_B0b_sub_187_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234127384442080447840003293184, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234050013189625111572822097920, 0, true⟩) (by decide +kernel) c4_B0b_sub_187_p6 c4_B0b_sub_187_p7) c4_B0b_sub_187_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234204755694535784107184488448, 0, true⟩) (by decide +kernel) c4_B0b_sub_187_p9 c4_B0b_sub_187_p10) c4_B0b_sub_187_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15420451 15420451) (.lf 16789956 16911946)) (.spT (.lf 15410096 15410096) (.lf 16781754 16895541))) (.lf 22592540 22592540)) (.spT (.spC (.spT (.lf 15399783 15399783) (.lf 16765398 16887411)) (.spT (.lf 15389513 15389513) (.lf 16765398 16879217))) (.lf 22562311 22562311))) (.spC (.spT (.lf 28334357 28334357) (.lf 31079540 31329079)) (.spT (.lf 28296446 28296446) (.lf 31034013 31283552)))) (.spT (.spC (.spT (.spC (.spT (.lf 15379287 15379287) (.lf 16749025 16871215)) (.spT (.lf 15369102 15369102) (.lf 16740843 16854850))) (.lf 22532334 22532334)) (.spT (.spC (.spT (.lf 15358961 15358961) (.lf 16724526 16843866)) (.spT (.lf 15348861 15348861) (.lf 16708178 16827517))) (.lf 22502607 22502607))) (.spC (.spT (.lf 28258851 28258851) (.lf 30988635 31238062)) (.spT (.lf 28221568 28221568) (.lf 30943219 31192647))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15338804 15338804) (.lf 16699988 16822344)) (.spT (.lf 15328788 15328788) (.lf 16691829 16806028))) (.lf 22473127 22473127)) (.spT (.spC (.spT (.lf 15318815 15318815) (.lf 16691861 16806092)) (.spT (.lf 15308883 15308883) (.lf 16675561 16789791))) (.lf 22443893 22443893))) (.spC (.spT (.lf 28184596 28184596) (.lf 30893917 31147081)) (.spT (.lf 28147932 28147932) (.lf 30878847 31116941)))) (.spT (.spC (.spT (.spC (.spT (.lf 15298993 15298993) (.lf 16660634 16775951)) (.spT (.lf 15289144 15289144) (.lf 16644348 16767808))) (.lf 22414902 22414902)) (.spT (.spC (.spT (.lf 15279336 15279336) (.lf 16644348 16759701)) (.spT (.lf 15269569 15269569) (.lf 16636216 16743439))) (.lf 22386154 22386154))) (.spC (.spT (.lf 28111574 28111574) (.lf 30822553 31077229)) (.spT (.lf 28075519 28075519) (.lf 30792424 31032034)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15259844 15259844) (.lf 16618357 16732599)) (.spT (.lf 15250159 15250159) (.lf 16602112 16716354))) (.lf 22357646 22357646)) (.spT (.spC (.spT (.lf 15240514 15240514) (.lf 16594073 16719317)) (.spT (.lf 15230910 15230910) (.lf 16594073 16703096))) (.lf 22329376 22329376))) (.spC (.spT (.lf 28039765 28039765) (.lf 30746918 30986352)) (.spT (.lf 28004311 28004311) (.lf 30716878 30956311)))) (.spT (.spC (.spT (.spC (.spT (.lf 15221347 15221347) (.lf 16579218 16694861)) (.spT (.lf 15211823 15211823) (.lf 16571119 16678662))) (.lf 22301343 22301343)) (.spT (.spC (.spT (.lf 15202340 15202340) (.lf 16554921 16667742)) (.spT (.lf 15192896 15192896) (.lf 16554921 16667742))) (.lf 22273545 22273545))) (.spC (.spT (.lf 27969154 27969154) (.lf 30671933 30911249)) (.spT (.lf 27934291 27934291) (.lf 30641951 30866276))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15183492 15183492) (.lf 16537449 16653508)) (.spT (.lf 15174128 15174128) (.lf 16537449 16637342))) (.lf 22245980 22245980)) (.spT (.spC (.spT (.lf 15164803 15164803) (.lf 16513283 16627883)) (.spT (.lf 15155517 15155517) (.lf 16513283 16619812))) (.lf 22218647 22218647))) (.spC (.spT (.lf 27899721 27899721) (.lf 30597226 30836366)) (.spT (.lf 27865441 27865441) (.lf 30567331 30791524)))) (.spT (.spC (.spT (.spC (.spT (.lf 15146271 15146271) (.lf 16498502 16610331)) (.spT (.lf 15137063 15137063) (.lf 16482374 16594204))) (.lf 22191544 22191544)) (.spT (.spC (.spT (.lf 15127895 15127895) (.lf 16474322 16584723)) (.spT (.lf 15118765 15118765) (.lf 16474322 16584723))) (.lf 22164670 22164670))) (.spC (.spT (.lf 27831450 27831450) (.lf 30537524 30764373)) (.spT (.lf 27797745 27797745) (.lf 30492769 30719619)))))) = true) ∧
    (evalC4Tree fn4_B0b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15109674 15109674) (.lf 16457794 16573683)) (.spT (.lf 15100621 15100621) (.lf 16441706 16557596))) (.lf 22138022 22138022)) (.spT (.spC (.spT (.lf 15091607 15091607) (.lf 16433744 16548181)) (.spT (.lf 15082631 15082631) (.lf 16425712 16540149))) (.lf 22111599 22111599))) (.spC (.spT (.lf 27764325 27764325) (.lf 30445917 30673305)) (.spT (.lf 27731187 27731187) (.lf 30416214 30643602)))) (.spT (.spC (.spT (.spC (.spT (.lf 15073693 15073693) (.lf 16419050 16530736)) (.spT (.lf 15064793 15064793) (.lf 16403000 16514686))) (.lf 22085400 22085400)) (.spT (.spC (.spT (.lf 15055930 15055930) (.lf 16403000 16506697)) (.spT (.lf 15047106 15047106) (.lf 16394987 16506697))) (.lf 22059422 22059422))) (.spC (.spT (.lf 27698329 27698329) (.lf 30375617 30601770)) (.spT (.lf 27665750 27665750) (.lf 30345925 30572077))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15038318 15038318) (.lf 16385661 16492449)) (.spT (.lf 15029569 15029569) (.lf 16377657 16484444))) (.lf 22033666 22033666)) (.spT (.spC (.spT (.lf 15020856 15020856) (.lf 16361694 16468497)) (.spT (.lf 15012181 15012181) (.lf 16345700 16452503))) (.lf 22008128 22008128))) (.spC (.spT (.lf 27633447 27633447) (.lf 30316348 30539608)) (.spT (.lf 27601419 27601419) (.lf 30271917 30495178)))) (.spT (.spC (.spT (.spC (.spT (.lf 15003543 15003543) (.lf 16347048 16448280)) (.spT (.lf 14994941 14994941) (.lf 16339062 16448280))) (.lf 21982807 21982807)) (.spT (.spC (.spT (.lf 14986377 14986377) (.lf 16323090 16432323)) (.spT (.lf 14977849 14977849) (.lf 16323090 16416367))) (.lf 21957703 21957703))) (.spC (.spT (.lf 27569663 27569663) (.lf 30242413 30456242)) (.spT (.lf 27538179 27538179) (.lf 30212850 30426680)))))) = true) :=
  ⟨c4_B0b_sub_185, c4_B0b_sub_186, c4_B0b_sub_187⟩
