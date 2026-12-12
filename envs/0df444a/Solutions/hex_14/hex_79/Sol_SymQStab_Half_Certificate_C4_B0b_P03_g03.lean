-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:21:18.600948+00:00
-- url     : https://prove2.me/submissions/3c11354a-af09-4076-a5f0-529c97ae4fdb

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

private theorem c4_B0b_sub_68_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11643815 11643815) (.lf 14239966 14239966)) (.spT (.lf 11621663 11621663) (.lf 14219146 14219146))) (.spC (.spT (.lf 16836116 16836116) (.lf 18014739 18264690)) (.spT (.lf 16816628 16816628) (.lf 17997198 18229608)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_68_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11599629 11599629) (.lf 14198441 14198441)) (.spT (.lf 11577710 11577710) (.lf 14177851 14177851))) (.spC (.spT (.lf 16797253 16797253) (.lf 17970809 18220613)) (.spT (.lf 16777991 16777991) (.lf 17962064 18194378)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_68_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23318399 23318399) (.lf 28512032 28512032)) (.spT (.lf 23286298 23286298) (.lf 28485251 28485251))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_68_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11555907 11555907) (.lf 14157374 14157374)) (.spT (.lf 11534218 11534218) (.lf 14137010 14137010))) (.spC (.spT (.lf 16758841 16758841) (.lf 17938590 18179864)) (.spT (.lf 16739803 16739803) (.lf 17921140 18153689)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_68_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11512642 11512642) (.lf 14116758 14116758)) (.spT (.lf 11491178 11491178) (.lf 14096617 14096617))) (.spC (.spT (.lf 16720874 16720874) (.lf 17903512 18144664)) (.spT (.lf 16702056 16702056) (.lf 17886113 18127265)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_68_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23254633 23254633) (.lf 28458892 28458892)) (.spT (.lf 23223395 23223395) (.lf 28432950 28432950))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_68_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11469826 11469826) (.lf 14076586 14076586)) (.spT (.lf 11448585 11448585) (.lf 14056664 14056664))) (.spC (.spT (.lf 16683345 16683345) (.lf 17865464 18101929)) (.spT (.lf 16664743 16664743) (.lf 17848102 18084567)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_68_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11427454 11427454) (.lf 14036850 14036850)) (.spT (.lf 11406431 11406431) (.lf 14017144 14017144))) (.spC (.spT (.lf 16646247 16646247) (.lf 17821953 18066978)) (.spT (.lf 16627858 16627858) (.lf 17813293 18049659)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_68_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23192579 23192579) (.lf 28407418 28407418)) (.spT (.lf 23162178 23162178) (.lf 28382289 28382289))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_68_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11385516 11385516) (.lf 13997545 13997545)) (.spT (.lf 11364709 11364709) (.lf 13978052 13978052))) (.spC (.spT (.lf 16609574 16609574) (.lf 17793435 18035838)) (.spT (.lf 16591394 16591394) (.lf 17784742 18018453)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_68_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11344009 11344009) (.lf 13958663 13958663)) (.spT (.lf 11323414 11323414) (.lf 13939379 13939379))) (.spC (.spT (.lf 16573318 16573318) (.lf 17758682 17993585)) (.spT (.lf 16555344 16555344) (.lf 17741331 17976234)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_68_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23132185 23132185) (.lf 28357556 28357556)) (.spT (.lf 23102593 23102593) (.lf 28333214 28333214))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_68 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11643815 11643815) (.lf 14239966 14239966)) (.spT (.lf 11621663 11621663) (.lf 14219146 14219146))) (.spC (.spT (.lf 16836116 16836116) (.lf 18014739 18264690)) (.spT (.lf 16816628 16816628) (.lf 17997198 18229608)))) (.spT (.spC (.spT (.lf 11599629 11599629) (.lf 14198441 14198441)) (.spT (.lf 11577710 11577710) (.lf 14177851 14177851))) (.spC (.spT (.lf 16797253 16797253) (.lf 17970809 18220613)) (.spT (.lf 16777991 16777991) (.lf 17962064 18194378))))) (.spC (.spT (.lf 23318399 23318399) (.lf 28512032 28512032)) (.spT (.lf 23286298 23286298) (.lf 28485251 28485251)))) (.spT (.spC (.spT (.spC (.spT (.lf 11555907 11555907) (.lf 14157374 14157374)) (.spT (.lf 11534218 11534218) (.lf 14137010 14137010))) (.spC (.spT (.lf 16758841 16758841) (.lf 17938590 18179864)) (.spT (.lf 16739803 16739803) (.lf 17921140 18153689)))) (.spT (.spC (.spT (.lf 11512642 11512642) (.lf 14116758 14116758)) (.spT (.lf 11491178 11491178) (.lf 14096617 14096617))) (.spC (.spT (.lf 16720874 16720874) (.lf 17903512 18144664)) (.spT (.lf 16702056 16702056) (.lf 17886113 18127265))))) (.spC (.spT (.lf 23254633 23254633) (.lf 28458892 28458892)) (.spT (.lf 23223395 23223395) (.lf 28432950 28432950))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11469826 11469826) (.lf 14076586 14076586)) (.spT (.lf 11448585 11448585) (.lf 14056664 14056664))) (.spC (.spT (.lf 16683345 16683345) (.lf 17865464 18101929)) (.spT (.lf 16664743 16664743) (.lf 17848102 18084567)))) (.spT (.spC (.spT (.lf 11427454 11427454) (.lf 14036850 14036850)) (.spT (.lf 11406431 11406431) (.lf 14017144 14017144))) (.spC (.spT (.lf 16646247 16646247) (.lf 17821953 18066978)) (.spT (.lf 16627858 16627858) (.lf 17813293 18049659))))) (.spC (.spT (.lf 23192579 23192579) (.lf 28407418 28407418)) (.spT (.lf 23162178 23162178) (.lf 28382289 28382289)))) (.spT (.spC (.spT (.spC (.spT (.lf 11385516 11385516) (.lf 13997545 13997545)) (.spT (.lf 11364709 11364709) (.lf 13978052 13978052))) (.spC (.spT (.lf 16609574 16609574) (.lf 17793435 18035838)) (.spT (.lf 16591394 16591394) (.lf 17784742 18018453)))) (.spT (.spC (.spT (.lf 11344009 11344009) (.lf 13958663 13958663)) (.spT (.lf 11323414 11323414) (.lf 13939379 13939379))) (.spC (.spT (.lf 16573318 16573318) (.lf 17758682 17993585)) (.spT (.lf 16555344 16555344) (.lf 17741331 17976234))))) (.spC (.spT (.lf 23132185 23132185) (.lf 28357556 28357556)) (.spT (.lf 23102593 23102593) (.lf 28333214 28333214)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩) (by decide +kernel) c4_B0b_sub_68_p0 c4_B0b_sub_68_p1) c4_B0b_sub_68_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩) (by decide +kernel) c4_B0b_sub_68_p3 c4_B0b_sub_68_p4) c4_B0b_sub_68_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩) (by decide +kernel) c4_B0b_sub_68_p6 c4_B0b_sub_68_p7) c4_B0b_sub_68_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩) (by decide +kernel) c4_B0b_sub_68_p9 c4_B0b_sub_68_p10) c4_B0b_sub_68_p11)))

private theorem c4_B0b_sub_69_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11302923 11302923) (.lf 13920198 13920198)) (.spT (.lf 11282537 11282537) (.lf 13901120 13901120))) (.spC (.spT (.lf 16537473 16537473) (.lf 17730118 17965013)) (.spT (.lf 16519703 16519703) (.lf 17704159 17947707)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_69_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11262254 11262254) (.lf 13882144 13882144)) (.spT (.lf 11242074 11242074) (.lf 13863268 13863268))) (.spC (.spT (.lf 16502033 16502033) (.lf 17695632 17930426)) (.spT (.lf 16484463 16484463) (.lf 17678368 17913162)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_69_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23073398 23073398) (.lf 28309255 28309255)) (.spT (.lf 23044591 23044591) (.lf 28285676 28285676))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_69_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11221995 11221995) (.lf 13844494 13844494)) (.spT (.lf 11202017 11202017) (.lf 13825818 13825818))) (.spC (.spT (.lf 16466992 16466992) (.lf 17661100 17890886)) (.spT (.lf 16449619 16449619) (.lf 17643886 17882279)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_69_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11182140 11182140) (.lf 13807242 13807242)) (.spT (.lf 11162362 11162362) (.lf 13788763 13788763))) (.spC (.spT (.lf 16432344 16432344) (.lf 17626639 17857630)) (.spT (.lf 16415165 16415165) (.lf 17609459 17840450)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_69_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23016168 23016168) (.lf 28262468 28262468)) (.spT (.lf 22988123 22988123) (.lf 28239627 28239627))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_69_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11142682 11142682) (.lf 13770382 13770382)) (.spT (.lf 11123101 11123101) (.lf 13752098 13752098))) (.spC (.spT (.lf 16398082 16398082) (.lf 17600894 17835890)) (.spT (.lf 16381095 16381095) (.lf 17575187 17810183)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_69_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11103617 11103617) (.lf 13733909 13733909)) (.spT (.lf 11084229 11084229) (.lf 13715816 13715816))) (.spC (.spT (.lf 16364202 16364202) (.lf 17565006 17799864)) (.spT (.lf 16347403 16347403) (.lf 17539264 17774122)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_69_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22960449 22960449) (.lf 28217146 28217146)) (.spT (.lf 22933141 22933141) (.lf 28195021 28195021))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_69_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11064937 11064937) (.lf 13697817 13697817)) (.spT (.lf 11045740 11045740) (.lf 13679912 13679912))) (.spC (.spT (.lf 16330697 16330697) (.lf 17527366 17762387)) (.spT (.lf 16314084 16314084) (.lf 17510250 17745270)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_69_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11026638 11026638) (.lf 13662100 13662100)) (.spT (.lf 11007629 11007629) (.lf 13644380 13644380))) (.spC (.spT (.lf 16297562 16297562) (.lf 17501691 17736612)) (.spT (.lf 16281131 16281131) (.lf 17484616 17719537)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_69_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22906194 22906194) (.lf 28173246 28173246)) (.spT (.lf 22879602 22879602) (.lf 28151815 28151815))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_69 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11302923 11302923) (.lf 13920198 13920198)) (.spT (.lf 11282537 11282537) (.lf 13901120 13901120))) (.spC (.spT (.lf 16537473 16537473) (.lf 17730118 17965013)) (.spT (.lf 16519703 16519703) (.lf 17704159 17947707)))) (.spT (.spC (.spT (.lf 11262254 11262254) (.lf 13882144 13882144)) (.spT (.lf 11242074 11242074) (.lf 13863268 13863268))) (.spC (.spT (.lf 16502033 16502033) (.lf 17695632 17930426)) (.spT (.lf 16484463 16484463) (.lf 17678368 17913162))))) (.spC (.spT (.lf 23073398 23073398) (.lf 28309255 28309255)) (.spT (.lf 23044591 23044591) (.lf 28285676 28285676)))) (.spT (.spC (.spT (.spC (.spT (.lf 11221995 11221995) (.lf 13844494 13844494)) (.spT (.lf 11202017 11202017) (.lf 13825818 13825818))) (.spC (.spT (.lf 16466992 16466992) (.lf 17661100 17890886)) (.spT (.lf 16449619 16449619) (.lf 17643886 17882279)))) (.spT (.spC (.spT (.lf 11182140 11182140) (.lf 13807242 13807242)) (.spT (.lf 11162362 11162362) (.lf 13788763 13788763))) (.spC (.spT (.lf 16432344 16432344) (.lf 17626639 17857630)) (.spT (.lf 16415165 16415165) (.lf 17609459 17840450))))) (.spC (.spT (.lf 23016168 23016168) (.lf 28262468 28262468)) (.spT (.lf 22988123 22988123) (.lf 28239627 28239627))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11142682 11142682) (.lf 13770382 13770382)) (.spT (.lf 11123101 11123101) (.lf 13752098 13752098))) (.spC (.spT (.lf 16398082 16398082) (.lf 17600894 17835890)) (.spT (.lf 16381095 16381095) (.lf 17575187 17810183)))) (.spT (.spC (.spT (.lf 11103617 11103617) (.lf 13733909 13733909)) (.spT (.lf 11084229 11084229) (.lf 13715816 13715816))) (.spC (.spT (.lf 16364202 16364202) (.lf 17565006 17799864)) (.spT (.lf 16347403 16347403) (.lf 17539264 17774122))))) (.spC (.spT (.lf 22960449 22960449) (.lf 28217146 28217146)) (.spT (.lf 22933141 22933141) (.lf 28195021 28195021)))) (.spT (.spC (.spT (.spC (.spT (.lf 11064937 11064937) (.lf 13697817 13697817)) (.spT (.lf 11045740 11045740) (.lf 13679912 13679912))) (.spC (.spT (.lf 16330697 16330697) (.lf 17527366 17762387)) (.spT (.lf 16314084 16314084) (.lf 17510250 17745270)))) (.spT (.spC (.spT (.lf 11026638 11026638) (.lf 13662100 13662100)) (.spT (.lf 11007629 11007629) (.lf 13644380 13644380))) (.spC (.spT (.lf 16297562 16297562) (.lf 17501691 17736612)) (.spT (.lf 16281131 16281131) (.lf 17484616 17719537))))) (.spC (.spT (.lf 22906194 22906194) (.lf 28173246 28173246)) (.spT (.lf 22879602 22879602) (.lf 28151815 28151815)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩) (by decide +kernel) c4_B0b_sub_69_p0 c4_B0b_sub_69_p1) c4_B0b_sub_69_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩) (by decide +kernel) c4_B0b_sub_69_p3 c4_B0b_sub_69_p4) c4_B0b_sub_69_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩) (by decide +kernel) c4_B0b_sub_69_p6 c4_B0b_sub_69_p7) c4_B0b_sub_69_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩) (by decide +kernel) c4_B0b_sub_69_p9 c4_B0b_sub_69_p10) c4_B0b_sub_69_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11643815 11643815) (.lf 14239966 14239966)) (.spT (.lf 11621663 11621663) (.lf 14219146 14219146))) (.spC (.spT (.lf 16836116 16836116) (.lf 18014739 18264690)) (.spT (.lf 16816628 16816628) (.lf 17997198 18229608)))) (.spT (.spC (.spT (.lf 11599629 11599629) (.lf 14198441 14198441)) (.spT (.lf 11577710 11577710) (.lf 14177851 14177851))) (.spC (.spT (.lf 16797253 16797253) (.lf 17970809 18220613)) (.spT (.lf 16777991 16777991) (.lf 17962064 18194378))))) (.spC (.spT (.lf 23318399 23318399) (.lf 28512032 28512032)) (.spT (.lf 23286298 23286298) (.lf 28485251 28485251)))) (.spT (.spC (.spT (.spC (.spT (.lf 11555907 11555907) (.lf 14157374 14157374)) (.spT (.lf 11534218 11534218) (.lf 14137010 14137010))) (.spC (.spT (.lf 16758841 16758841) (.lf 17938590 18179864)) (.spT (.lf 16739803 16739803) (.lf 17921140 18153689)))) (.spT (.spC (.spT (.lf 11512642 11512642) (.lf 14116758 14116758)) (.spT (.lf 11491178 11491178) (.lf 14096617 14096617))) (.spC (.spT (.lf 16720874 16720874) (.lf 17903512 18144664)) (.spT (.lf 16702056 16702056) (.lf 17886113 18127265))))) (.spC (.spT (.lf 23254633 23254633) (.lf 28458892 28458892)) (.spT (.lf 23223395 23223395) (.lf 28432950 28432950))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11469826 11469826) (.lf 14076586 14076586)) (.spT (.lf 11448585 11448585) (.lf 14056664 14056664))) (.spC (.spT (.lf 16683345 16683345) (.lf 17865464 18101929)) (.spT (.lf 16664743 16664743) (.lf 17848102 18084567)))) (.spT (.spC (.spT (.lf 11427454 11427454) (.lf 14036850 14036850)) (.spT (.lf 11406431 11406431) (.lf 14017144 14017144))) (.spC (.spT (.lf 16646247 16646247) (.lf 17821953 18066978)) (.spT (.lf 16627858 16627858) (.lf 17813293 18049659))))) (.spC (.spT (.lf 23192579 23192579) (.lf 28407418 28407418)) (.spT (.lf 23162178 23162178) (.lf 28382289 28382289)))) (.spT (.spC (.spT (.spC (.spT (.lf 11385516 11385516) (.lf 13997545 13997545)) (.spT (.lf 11364709 11364709) (.lf 13978052 13978052))) (.spC (.spT (.lf 16609574 16609574) (.lf 17793435 18035838)) (.spT (.lf 16591394 16591394) (.lf 17784742 18018453)))) (.spT (.spC (.spT (.lf 11344009 11344009) (.lf 13958663 13958663)) (.spT (.lf 11323414 11323414) (.lf 13939379 13939379))) (.spC (.spT (.lf 16573318 16573318) (.lf 17758682 17993585)) (.spT (.lf 16555344 16555344) (.lf 17741331 17976234))))) (.spC (.spT (.lf 23132185 23132185) (.lf 28357556 28357556)) (.spT (.lf 23102593 23102593) (.lf 28333214 28333214)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11302923 11302923) (.lf 13920198 13920198)) (.spT (.lf 11282537 11282537) (.lf 13901120 13901120))) (.spC (.spT (.lf 16537473 16537473) (.lf 17730118 17965013)) (.spT (.lf 16519703 16519703) (.lf 17704159 17947707)))) (.spT (.spC (.spT (.lf 11262254 11262254) (.lf 13882144 13882144)) (.spT (.lf 11242074 11242074) (.lf 13863268 13863268))) (.spC (.spT (.lf 16502033 16502033) (.lf 17695632 17930426)) (.spT (.lf 16484463 16484463) (.lf 17678368 17913162))))) (.spC (.spT (.lf 23073398 23073398) (.lf 28309255 28309255)) (.spT (.lf 23044591 23044591) (.lf 28285676 28285676)))) (.spT (.spC (.spT (.spC (.spT (.lf 11221995 11221995) (.lf 13844494 13844494)) (.spT (.lf 11202017 11202017) (.lf 13825818 13825818))) (.spC (.spT (.lf 16466992 16466992) (.lf 17661100 17890886)) (.spT (.lf 16449619 16449619) (.lf 17643886 17882279)))) (.spT (.spC (.spT (.lf 11182140 11182140) (.lf 13807242 13807242)) (.spT (.lf 11162362 11162362) (.lf 13788763 13788763))) (.spC (.spT (.lf 16432344 16432344) (.lf 17626639 17857630)) (.spT (.lf 16415165 16415165) (.lf 17609459 17840450))))) (.spC (.spT (.lf 23016168 23016168) (.lf 28262468 28262468)) (.spT (.lf 22988123 22988123) (.lf 28239627 28239627))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11142682 11142682) (.lf 13770382 13770382)) (.spT (.lf 11123101 11123101) (.lf 13752098 13752098))) (.spC (.spT (.lf 16398082 16398082) (.lf 17600894 17835890)) (.spT (.lf 16381095 16381095) (.lf 17575187 17810183)))) (.spT (.spC (.spT (.lf 11103617 11103617) (.lf 13733909 13733909)) (.spT (.lf 11084229 11084229) (.lf 13715816 13715816))) (.spC (.spT (.lf 16364202 16364202) (.lf 17565006 17799864)) (.spT (.lf 16347403 16347403) (.lf 17539264 17774122))))) (.spC (.spT (.lf 22960449 22960449) (.lf 28217146 28217146)) (.spT (.lf 22933141 22933141) (.lf 28195021 28195021)))) (.spT (.spC (.spT (.spC (.spT (.lf 11064937 11064937) (.lf 13697817 13697817)) (.spT (.lf 11045740 11045740) (.lf 13679912 13679912))) (.spC (.spT (.lf 16330697 16330697) (.lf 17527366 17762387)) (.spT (.lf 16314084 16314084) (.lf 17510250 17745270)))) (.spT (.spC (.spT (.lf 11026638 11026638) (.lf 13662100 13662100)) (.spT (.lf 11007629 11007629) (.lf 13644380 13644380))) (.spC (.spT (.lf 16297562 16297562) (.lf 17501691 17736612)) (.spT (.lf 16281131 16281131) (.lf 17484616 17719537))))) (.spC (.spT (.lf 22906194 22906194) (.lf 28173246 28173246)) (.spT (.lf 22879602 22879602) (.lf 28151815 28151815)))))) = true) :=
  ⟨c4_B0b_sub_68, c4_B0b_sub_69⟩
