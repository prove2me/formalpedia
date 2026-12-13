-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P03_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:32:25.202308+00:00
-- url     : https://prove2.me/submissions/acb8a1b8-0104-4977-97fc-48732f9103cf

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

private theorem c4_B1a_sub_66_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38892281 38892281) (.lf 42311540 45324121)) (.spT (.lf 38774071 38774071) (.lf 42228940 45220872))) (.spC (.spT (.lf 38660662 38660662) (.lf 42125892 45117703)) (.spT (.lf 38551836 38551836) (.lf 42043695 44994408)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_66_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38447388 38447388) (.lf 41961577 44891620)) (.spT (.lf 38347126 38347126) (.lf 41879701 44789274))) (.spC (.spT (.lf 38250867 38250867) (.lf 41798034 44707657)) (.spT (.lf 38158441 38158441) (.lf 41736836 44626060)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_66_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38069686 38069686) (.lf 41655966 44544969)) (.spT (.lf 37984448 37984448) (.lf 41615326 44463689))) (.spC (.spT (.lf 37902583 37902583) (.lf 41534095 44382469)) (.spT (.lf 37823953 37823953) (.lf 41473284 44301387)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_66_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37748429 37748429) (.lf 41412620 44220621)) (.spT (.lf 37675888 37675888) (.lf 41372198 44159988))) (.spC (.spT (.lf 37606214 37606214) (.lf 41311713 44099531)) (.spT (.lf 37539295 37539295) (.lf 41271389 44039046)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_66_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37475026 37475026) (.lf 41213258 43980849)) (.spT (.lf 37413307 37413307) (.lf 41173031 43920507))) (.spC (.spT (.lf 37354043 37354043) (.lf 41132842 43860244)) (.spT (.lf 37297145 37297145) (.lf 41092693 43820095)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_66_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37242524 37242524) (.lf 41052632 43759969)) (.spT (.lf 37190100 37190100) (.lf 41012561 43719898))) (.spC (.spT (.lf 37139794 37139794) (.lf 40992525 43679837)) (.spT (.lf 37091532 37091532) (.lf 40952513 43639825)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_66_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37045241 37045241) (.lf 40932779 43600114)) (.spT (.lf 37000856 37000856) (.lf 40892826 43540183))) (.spC (.spT (.lf 36958309 36958309) (.lf 40872878 43520255)) (.spT (.lf 36917540 36917540) (.lf 40852930 43480359)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_66_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36878488 36878488) (.lf 40813054 43440474)) (.spT (.lf 36841098 36841098) (.lf 40793136 43420555))) (.spC (.spT (.lf 36805314 36805314) (.lf 40773217 43380708)) (.spT (.lf 36771086 36771086) (.lf 40753308 43360799)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_66 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38892281 38892281) (.lf 42311540 45324121)) (.spT (.lf 38774071 38774071) (.lf 42228940 45220872))) (.spC (.spT (.lf 38660662 38660662) (.lf 42125892 45117703)) (.spT (.lf 38551836 38551836) (.lf 42043695 44994408)))) (.spC (.spC (.spT (.lf 38447388 38447388) (.lf 41961577 44891620)) (.spT (.lf 38347126 38347126) (.lf 41879701 44789274))) (.spC (.spT (.lf 38250867 38250867) (.lf 41798034 44707657)) (.spT (.lf 38158441 38158441) (.lf 41736836 44626060))))) (.spC (.spC (.spC (.spT (.lf 38069686 38069686) (.lf 41655966 44544969)) (.spT (.lf 37984448 37984448) (.lf 41615326 44463689))) (.spC (.spT (.lf 37902583 37902583) (.lf 41534095 44382469)) (.spT (.lf 37823953 37823953) (.lf 41473284 44301387)))) (.spC (.spC (.spT (.lf 37748429 37748429) (.lf 41412620 44220621)) (.spT (.lf 37675888 37675888) (.lf 41372198 44159988))) (.spC (.spT (.lf 37606214 37606214) (.lf 41311713 44099531)) (.spT (.lf 37539295 37539295) (.lf 41271389 44039046)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37475026 37475026) (.lf 41213258 43980849)) (.spT (.lf 37413307 37413307) (.lf 41173031 43920507))) (.spC (.spT (.lf 37354043 37354043) (.lf 41132842 43860244)) (.spT (.lf 37297145 37297145) (.lf 41092693 43820095)))) (.spC (.spC (.spT (.lf 37242524 37242524) (.lf 41052632 43759969)) (.spT (.lf 37190100 37190100) (.lf 41012561 43719898))) (.spC (.spT (.lf 37139794 37139794) (.lf 40992525 43679837)) (.spT (.lf 37091532 37091532) (.lf 40952513 43639825))))) (.spC (.spC (.spC (.spT (.lf 37045241 37045241) (.lf 40932779 43600114)) (.spT (.lf 37000856 37000856) (.lf 40892826 43540183))) (.spC (.spT (.lf 36958309 36958309) (.lf 40872878 43520255)) (.spT (.lf 36917540 36917540) (.lf 40852930 43480359)))) (.spC (.spC (.spT (.lf 36878488 36878488) (.lf 40813054 43440474)) (.spT (.lf 36841098 36841098) (.lf 40793136 43420555))) (.spC (.spT (.lf 36805314 36805314) (.lf 40773217 43380708)) (.spT (.lf 36771086 36771086) (.lf 40753308 43360799))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B1a_sub_66_p0 c4_B1a_sub_66_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B1a_sub_66_p2 c4_B1a_sub_66_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B1a_sub_66_p4 c4_B1a_sub_66_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B1a_sub_66_p6 c4_B1a_sub_66_p7)))

private theorem c4_B1a_sub_67_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36738361 36738361) (.lf 40737327 43325326)) (.spT (.lf 36707094 36707094) (.lf 47374246 47374246))) (.spC (.spT (.lf 36677239 36677239) (.lf 47365499 47365499)) (.spT (.lf 36648750 36648750) (.lf 47358032 47358032)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_67_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36621587 36621587) (.lf 47351804 47351804)) (.spT (.lf 36595708 36595708) (.lf 47346776 47346776))) (.spC (.spT (.lf 36571075 36571075) (.lf 47342911 47342911)) (.spT (.lf 36547650 36547650) (.lf 47340172 47340172)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_67_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36525398 36525398) (.lf 47338527 47338527)) (.spT (.lf 36504284 36504284) (.lf 47337940 47337940))) (.spC (.spT (.lf 36484274 36484274) (.lf 47338381 47338381)) (.spT (.lf 36465338 36465338) (.lf 47339819 47339819)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_67_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36447443 36447443) (.lf 47342224 47342224)) (.spT (.lf 36430562 36430562) (.lf 47345568 47345568))) (.spC (.spT (.lf 36414664 36414664) (.lf 47349823 47349823)) (.spT (.lf 36399722 36399722) (.lf 47354965 47354965)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_67_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36385711 36385711) (.lf 47360966 47360966)) (.spT (.lf 36372604 36372604) (.lf 47367803 47367803))) (.spC (.spT (.lf 36360377 36360377) (.lf 47375452 47375452)) (.spT (.lf 36349006 36349006) (.lf 47383891 47383891)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_67_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36338469 36338469) (.lf 47393098 47393098)) (.spT (.lf 36328742 36328742) (.lf 47403051 47403051))) (.spC (.spT (.lf 36319806 36319806) (.lf 47413731 47413731)) (.spT (.lf 36311639 36311639) (.lf 47425117 47425117)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_67_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36304221 36304221) (.lf 47437191 47437191)) (.spT (.lf 36297533 36297533) (.lf 47449935 47449935))) (.spC (.spT (.lf 36291556 36291556) (.lf 47463331 47463331)) (.spT (.lf 36286273 36286273) (.lf 47477361 47477361)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_67_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36281666 36281666) (.lf 47492010 47492010)) (.spT (.lf 36277718 36277718) (.lf 47507261 47507261))) (.spC (.spT (.lf 36274413 36274413) (.lf 47523099 47523099)) (.spT (.lf 36271735 36271735) (.lf 47539509 47539509)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_67 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36738361 36738361) (.lf 40737327 43325326)) (.spT (.lf 36707094 36707094) (.lf 47374246 47374246))) (.spC (.spT (.lf 36677239 36677239) (.lf 47365499 47365499)) (.spT (.lf 36648750 36648750) (.lf 47358032 47358032)))) (.spC (.spC (.spT (.lf 36621587 36621587) (.lf 47351804 47351804)) (.spT (.lf 36595708 36595708) (.lf 47346776 47346776))) (.spC (.spT (.lf 36571075 36571075) (.lf 47342911 47342911)) (.spT (.lf 36547650 36547650) (.lf 47340172 47340172))))) (.spC (.spC (.spC (.spT (.lf 36525398 36525398) (.lf 47338527 47338527)) (.spT (.lf 36504284 36504284) (.lf 47337940 47337940))) (.spC (.spT (.lf 36484274 36484274) (.lf 47338381 47338381)) (.spT (.lf 36465338 36465338) (.lf 47339819 47339819)))) (.spC (.spC (.spT (.lf 36447443 36447443) (.lf 47342224 47342224)) (.spT (.lf 36430562 36430562) (.lf 47345568 47345568))) (.spC (.spT (.lf 36414664 36414664) (.lf 47349823 47349823)) (.spT (.lf 36399722 36399722) (.lf 47354965 47354965)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36385711 36385711) (.lf 47360966 47360966)) (.spT (.lf 36372604 36372604) (.lf 47367803 47367803))) (.spC (.spT (.lf 36360377 36360377) (.lf 47375452 47375452)) (.spT (.lf 36349006 36349006) (.lf 47383891 47383891)))) (.spC (.spC (.spT (.lf 36338469 36338469) (.lf 47393098 47393098)) (.spT (.lf 36328742 36328742) (.lf 47403051 47403051))) (.spC (.spT (.lf 36319806 36319806) (.lf 47413731 47413731)) (.spT (.lf 36311639 36311639) (.lf 47425117 47425117))))) (.spC (.spC (.spC (.spT (.lf 36304221 36304221) (.lf 47437191 47437191)) (.spT (.lf 36297533 36297533) (.lf 47449935 47449935))) (.spC (.spT (.lf 36291556 36291556) (.lf 47463331 47463331)) (.spT (.lf 36286273 36286273) (.lf 47477361 47477361)))) (.spC (.spC (.spT (.lf 36281666 36281666) (.lf 47492010 47492010)) (.spT (.lf 36277718 36277718) (.lf 47507261 47507261))) (.spC (.spT (.lf 36274413 36274413) (.lf 47523099 47523099)) (.spT (.lf 36271735 36271735) (.lf 47539509 47539509))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B1a_sub_67_p0 c4_B1a_sub_67_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B1a_sub_67_p2 c4_B1a_sub_67_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B1a_sub_67_p4 c4_B1a_sub_67_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B1a_sub_67_p6 c4_B1a_sub_67_p7)))

private theorem c4_B1a_sub_68_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 61386032 66027322) (.lf 61386032 66027322)) (.lf 83475669 83475669)) (.spT (.spC (.lf 61079694 65686842) (.lf 61079694 65686842)) (.lf 83474505 83474505))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_68_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 61079694 65652294) (.lf 61079694 65652294)) (.lf 83488218 83488218)) (.spT (.spC (.lf 61079694 65617747) (.lf 61079694 65617747)) (.lf 83515408 83515408))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_68_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 61079680 65583202) (.lf 61079680 65583202)) (.lf 83554837 83554837)) (.spT (.spC (.lf 61079680 65548655) (.lf 61079680 65548655)) (.lf 83605405 83605405))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_68_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 61109504 65543527) (.lf 61109504 65543527)) (.lf 83666132 83666132)) (.spT (.spC (.lf 60862708 65261745) (.lf 60862708 65261745)) (.lf 83736141 83736141))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_68_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 61198831 65285662) (.lf 61198831 65285662)) (.lf 83814650 83814650)) (.spT (.spC (.lf 61228727 65280386) (.lf 61228727 65280386)) (.lf 83900954 83900954))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_68_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 61011197 65304449) (.lf 61011197 65304449)) (.lf 83994420 83994420)) (.spT (.spC (.lf 61070808 65328564) (.lf 61070808 65328564)) (.lf 84094474 84094474))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_68_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 61130477 65387351) (.lf 61130477 65387351)) (.lf 84200601 84200601)) (.spT (.spC (.lf 61190204 65411513) (.lf 61190204 65411513)) (.lf 84312332 84312332))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_68_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 61279867 65465170) (.lf 61160180 65345483)) (.lf 84429242 84429242)) (.spT (.spC (.lf 61090723 65239966) (.lf 61090723 65239966)) (.lf 84550943 84550943))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_68 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 61386032 66027322) (.lf 61386032 66027322)) (.lf 83475669 83475669)) (.spT (.spC (.lf 61079694 65686842) (.lf 61079694 65686842)) (.lf 83474505 83474505))) (.spC (.spT (.spC (.lf 61079694 65652294) (.lf 61079694 65652294)) (.lf 83488218 83488218)) (.spT (.spC (.lf 61079694 65617747) (.lf 61079694 65617747)) (.lf 83515408 83515408)))) (.spC (.spC (.spT (.spC (.lf 61079680 65583202) (.lf 61079680 65583202)) (.lf 83554837 83554837)) (.spT (.spC (.lf 61079680 65548655) (.lf 61079680 65548655)) (.lf 83605405 83605405))) (.spC (.spT (.spC (.lf 61109504 65543527) (.lf 61109504 65543527)) (.lf 83666132 83666132)) (.spT (.spC (.lf 60862708 65261745) (.lf 60862708 65261745)) (.lf 83736141 83736141))))) (.spC (.spC (.spC (.spT (.spC (.lf 61198831 65285662) (.lf 61198831 65285662)) (.lf 83814650 83814650)) (.spT (.spC (.lf 61228727 65280386) (.lf 61228727 65280386)) (.lf 83900954 83900954))) (.spC (.spT (.spC (.lf 61011197 65304449) (.lf 61011197 65304449)) (.lf 83994420 83994420)) (.spT (.spC (.lf 61070808 65328564) (.lf 61070808 65328564)) (.lf 84094474 84094474)))) (.spC (.spC (.spT (.spC (.lf 61130477 65387351) (.lf 61130477 65387351)) (.lf 84200601 84200601)) (.spT (.spC (.lf 61190204 65411513) (.lf 61190204 65411513)) (.lf 84312332 84312332))) (.spC (.spT (.spC (.lf 61279867 65465170) (.lf 61160180 65345483)) (.lf 84429242 84429242)) (.spT (.spC (.lf 61090723 65239966) (.lf 61090723 65239966)) (.lf 84550943 84550943)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B1a_sub_68_p0 c4_B1a_sub_68_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B1a_sub_68_p2 c4_B1a_sub_68_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B1a_sub_68_p4 c4_B1a_sub_68_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B1a_sub_68_p6 c4_B1a_sub_68_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38892281 38892281) (.lf 42311540 45324121)) (.spT (.lf 38774071 38774071) (.lf 42228940 45220872))) (.spC (.spT (.lf 38660662 38660662) (.lf 42125892 45117703)) (.spT (.lf 38551836 38551836) (.lf 42043695 44994408)))) (.spC (.spC (.spT (.lf 38447388 38447388) (.lf 41961577 44891620)) (.spT (.lf 38347126 38347126) (.lf 41879701 44789274))) (.spC (.spT (.lf 38250867 38250867) (.lf 41798034 44707657)) (.spT (.lf 38158441 38158441) (.lf 41736836 44626060))))) (.spC (.spC (.spC (.spT (.lf 38069686 38069686) (.lf 41655966 44544969)) (.spT (.lf 37984448 37984448) (.lf 41615326 44463689))) (.spC (.spT (.lf 37902583 37902583) (.lf 41534095 44382469)) (.spT (.lf 37823953 37823953) (.lf 41473284 44301387)))) (.spC (.spC (.spT (.lf 37748429 37748429) (.lf 41412620 44220621)) (.spT (.lf 37675888 37675888) (.lf 41372198 44159988))) (.spC (.spT (.lf 37606214 37606214) (.lf 41311713 44099531)) (.spT (.lf 37539295 37539295) (.lf 41271389 44039046)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37475026 37475026) (.lf 41213258 43980849)) (.spT (.lf 37413307 37413307) (.lf 41173031 43920507))) (.spC (.spT (.lf 37354043 37354043) (.lf 41132842 43860244)) (.spT (.lf 37297145 37297145) (.lf 41092693 43820095)))) (.spC (.spC (.spT (.lf 37242524 37242524) (.lf 41052632 43759969)) (.spT (.lf 37190100 37190100) (.lf 41012561 43719898))) (.spC (.spT (.lf 37139794 37139794) (.lf 40992525 43679837)) (.spT (.lf 37091532 37091532) (.lf 40952513 43639825))))) (.spC (.spC (.spC (.spT (.lf 37045241 37045241) (.lf 40932779 43600114)) (.spT (.lf 37000856 37000856) (.lf 40892826 43540183))) (.spC (.spT (.lf 36958309 36958309) (.lf 40872878 43520255)) (.spT (.lf 36917540 36917540) (.lf 40852930 43480359)))) (.spC (.spC (.spT (.lf 36878488 36878488) (.lf 40813054 43440474)) (.spT (.lf 36841098 36841098) (.lf 40793136 43420555))) (.spC (.spT (.lf 36805314 36805314) (.lf 40773217 43380708)) (.spT (.lf 36771086 36771086) (.lf 40753308 43360799))))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36738361 36738361) (.lf 40737327 43325326)) (.spT (.lf 36707094 36707094) (.lf 47374246 47374246))) (.spC (.spT (.lf 36677239 36677239) (.lf 47365499 47365499)) (.spT (.lf 36648750 36648750) (.lf 47358032 47358032)))) (.spC (.spC (.spT (.lf 36621587 36621587) (.lf 47351804 47351804)) (.spT (.lf 36595708 36595708) (.lf 47346776 47346776))) (.spC (.spT (.lf 36571075 36571075) (.lf 47342911 47342911)) (.spT (.lf 36547650 36547650) (.lf 47340172 47340172))))) (.spC (.spC (.spC (.spT (.lf 36525398 36525398) (.lf 47338527 47338527)) (.spT (.lf 36504284 36504284) (.lf 47337940 47337940))) (.spC (.spT (.lf 36484274 36484274) (.lf 47338381 47338381)) (.spT (.lf 36465338 36465338) (.lf 47339819 47339819)))) (.spC (.spC (.spT (.lf 36447443 36447443) (.lf 47342224 47342224)) (.spT (.lf 36430562 36430562) (.lf 47345568 47345568))) (.spC (.spT (.lf 36414664 36414664) (.lf 47349823 47349823)) (.spT (.lf 36399722 36399722) (.lf 47354965 47354965)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36385711 36385711) (.lf 47360966 47360966)) (.spT (.lf 36372604 36372604) (.lf 47367803 47367803))) (.spC (.spT (.lf 36360377 36360377) (.lf 47375452 47375452)) (.spT (.lf 36349006 36349006) (.lf 47383891 47383891)))) (.spC (.spC (.spT (.lf 36338469 36338469) (.lf 47393098 47393098)) (.spT (.lf 36328742 36328742) (.lf 47403051 47403051))) (.spC (.spT (.lf 36319806 36319806) (.lf 47413731 47413731)) (.spT (.lf 36311639 36311639) (.lf 47425117 47425117))))) (.spC (.spC (.spC (.spT (.lf 36304221 36304221) (.lf 47437191 47437191)) (.spT (.lf 36297533 36297533) (.lf 47449935 47449935))) (.spC (.spT (.lf 36291556 36291556) (.lf 47463331 47463331)) (.spT (.lf 36286273 36286273) (.lf 47477361 47477361)))) (.spC (.spC (.spT (.lf 36281666 36281666) (.lf 47492010 47492010)) (.spT (.lf 36277718 36277718) (.lf 47507261 47507261))) (.spC (.spT (.lf 36274413 36274413) (.lf 47523099 47523099)) (.spT (.lf 36271735 36271735) (.lf 47539509 47539509))))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 61386032 66027322) (.lf 61386032 66027322)) (.lf 83475669 83475669)) (.spT (.spC (.lf 61079694 65686842) (.lf 61079694 65686842)) (.lf 83474505 83474505))) (.spC (.spT (.spC (.lf 61079694 65652294) (.lf 61079694 65652294)) (.lf 83488218 83488218)) (.spT (.spC (.lf 61079694 65617747) (.lf 61079694 65617747)) (.lf 83515408 83515408)))) (.spC (.spC (.spT (.spC (.lf 61079680 65583202) (.lf 61079680 65583202)) (.lf 83554837 83554837)) (.spT (.spC (.lf 61079680 65548655) (.lf 61079680 65548655)) (.lf 83605405 83605405))) (.spC (.spT (.spC (.lf 61109504 65543527) (.lf 61109504 65543527)) (.lf 83666132 83666132)) (.spT (.spC (.lf 60862708 65261745) (.lf 60862708 65261745)) (.lf 83736141 83736141))))) (.spC (.spC (.spC (.spT (.spC (.lf 61198831 65285662) (.lf 61198831 65285662)) (.lf 83814650 83814650)) (.spT (.spC (.lf 61228727 65280386) (.lf 61228727 65280386)) (.lf 83900954 83900954))) (.spC (.spT (.spC (.lf 61011197 65304449) (.lf 61011197 65304449)) (.lf 83994420 83994420)) (.spT (.spC (.lf 61070808 65328564) (.lf 61070808 65328564)) (.lf 84094474 84094474)))) (.spC (.spC (.spT (.spC (.lf 61130477 65387351) (.lf 61130477 65387351)) (.lf 84200601 84200601)) (.spT (.spC (.lf 61190204 65411513) (.lf 61190204 65411513)) (.lf 84312332 84312332))) (.spC (.spT (.spC (.lf 61279867 65465170) (.lf 61160180 65345483)) (.lf 84429242 84429242)) (.spT (.spC (.lf 61090723 65239966) (.lf 61090723 65239966)) (.lf 84550943 84550943)))))) = true) :=
  ⟨c4_B1a_sub_66, c4_B1a_sub_67, c4_B1a_sub_68⟩
