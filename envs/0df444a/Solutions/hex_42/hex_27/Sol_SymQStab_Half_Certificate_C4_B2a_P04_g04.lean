-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P04_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:54.270116+00:00
-- url     : https://prove2.me/submissions/318fe820-444e-47ed-a9a8-27b5e010e1cb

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_92_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15957356 15957356) (.lf 21090777 21090777)) (.spT (.lf 15925995 15925995) (.lf 21059699 21059699))) (.spC (.spT (.lf 26224198 26224198) (.lf 27224677 29960416)) (.spT (.lf 26193402 26193402) (.lf 27198065 29933804)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_92_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15894858 15894858) (.lf 21028867 21028867)) (.spT (.lf 15863942 15863942) (.lf 20998280 20998280))) (.spC (.spT (.lf 26162876 26162876) (.lf 27171556 29884524)) (.spT (.lf 26132617 26132617) (.lf 27144995 29857963)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_92_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15833244 15833244) (.lf 20967934 20967934)) (.spT (.lf 15802764 15802764) (.lf 20937827 20937827))) (.spC (.spT (.lf 26102623 26102623) (.lf 27118486 29826574)) (.spT (.lf 26072890 26072890) (.lf 27092003 29786850)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_92_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15772498 15772498) (.lf 20907957 20907957)) (.spT (.lf 15742444 15742444) (.lf 20878322 20878322))) (.spC (.spT (.lf 26043417 26043417) (.lf 27065572 29753347)) (.spT (.lf 26014200 26014200) (.lf 27039141 29726916)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_92_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15712601 15712601) (.lf 20848920 20848920)) (.spT (.lf 14851922 16302435) (.lf 20819748 20819748))) (.spC (.spT (.lf 25985238 25985238) (.lf 27026207 29699735)) (.spT (.lf 25956528 25956528) (.lf 26999840 29660185)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_92_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14830177 16277245) (.lf 20790804 20790804)) (.spT (.lf 14815680 16246109) (.lf 20762085 20762085))) (.spC (.spT (.lf 25928068 25928068) (.lf 26973447 29624389)) (.spT (.lf 25899855 25899855) (.lf 26947132 29598074)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_92_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14786828 16214184) (.lf 20733591 20733591)) (.spT (.lf 14765136 16184423) (.lf 20705318 20705318))) (.spC (.spT (.lf 25871887 25871887) (.lf 26924582 29562231)) (.spT (.lf 25844162 25844162) (.lf 26898289 29535938)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_92_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14715291 16138047) (.lf 20677265 20677265)) (.spT (.lf 14686634 16109848) (.lf 20649430 20649430))) (.spC (.spT (.lf 25816677 25816677) (.lf 26881452 29508678)) (.spT (.lf 25789430 25789430) (.lf 26855251 29469377)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_92 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15957356 15957356) (.lf 21090777 21090777)) (.spT (.lf 15925995 15925995) (.lf 21059699 21059699))) (.spC (.spT (.lf 26224198 26224198) (.lf 27224677 29960416)) (.spT (.lf 26193402 26193402) (.lf 27198065 29933804)))) (.spT (.spC (.spT (.lf 15894858 15894858) (.lf 21028867 21028867)) (.spT (.lf 15863942 15863942) (.lf 20998280 20998280))) (.spC (.spT (.lf 26162876 26162876) (.lf 27171556 29884524)) (.spT (.lf 26132617 26132617) (.lf 27144995 29857963))))) (.spC (.spT (.spC (.spT (.lf 15833244 15833244) (.lf 20967934 20967934)) (.spT (.lf 15802764 15802764) (.lf 20937827 20937827))) (.spC (.spT (.lf 26102623 26102623) (.lf 27118486 29826574)) (.spT (.lf 26072890 26072890) (.lf 27092003 29786850)))) (.spT (.spC (.spT (.lf 15772498 15772498) (.lf 20907957 20907957)) (.spT (.lf 15742444 15742444) (.lf 20878322 20878322))) (.spC (.spT (.lf 26043417 26043417) (.lf 27065572 29753347)) (.spT (.lf 26014200 26014200) (.lf 27039141 29726916)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15712601 15712601) (.lf 20848920 20848920)) (.spT (.lf 14851922 16302435) (.lf 20819748 20819748))) (.spC (.spT (.lf 25985238 25985238) (.lf 27026207 29699735)) (.spT (.lf 25956528 25956528) (.lf 26999840 29660185)))) (.spT (.spC (.spT (.lf 14830177 16277245) (.lf 20790804 20790804)) (.spT (.lf 14815680 16246109) (.lf 20762085 20762085))) (.spC (.spT (.lf 25928068 25928068) (.lf 26973447 29624389)) (.spT (.lf 25899855 25899855) (.lf 26947132 29598074))))) (.spC (.spT (.spC (.spT (.lf 14786828 16214184) (.lf 20733591 20733591)) (.spT (.lf 14765136 16184423) (.lf 20705318 20705318))) (.spC (.spT (.lf 25871887 25871887) (.lf 26924582 29562231)) (.spT (.lf 25844162 25844162) (.lf 26898289 29535938)))) (.spT (.spC (.spT (.lf 14715291 16138047) (.lf 20677265 20677265)) (.spT (.lf 14686634 16109848) (.lf 20649430 20649430))) (.spC (.spT (.lf 25816677 25816677) (.lf 26881452 29508678)) (.spT (.lf 25789430 25789430) (.lf 26855251 29469377))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) c4_B2a_sub_92_p0 c4_B2a_sub_92_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) c4_B2a_sub_92_p2 c4_B2a_sub_92_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) c4_B2a_sub_92_p4 c4_B2a_sub_92_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) c4_B2a_sub_92_p6 c4_B2a_sub_92_p7)))

private theorem c4_B2a_sub_93_p0 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14665570 16068880) (.lf 20621810 20621810)) (.spT (.lf 14651276 16054814) (.lf 20594403 20594403))) (.spC (.spT (.lf 25762420 25762420) (.lf 26824023 29447691)) (.spT (.lf 25735643 25735643) (.lf 26810913 29408360)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_93_p1 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩ ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14622702 16014498) (.lf 20567208 20567208)) (.spT (.lf 14575159 16000459) (.lf 20540223 20540223))) (.spC (.spT (.lf 25709098 25709098) (.lf 26784794 29383680)) (.spT (.lf 25682782 25682782) (.lf 26771709 29357510)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_93_p2 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩ ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14553757 15969837) (.lf 20513445 20513445)) (.spT (.lf 14525359 15941828) (.lf 20486873 20486873))) (.spC (.spT (.lf 25656694 25656694) (.lf 26745475 29326506)) (.spT (.lf 25630831 25630831) (.lf 26719370 29287347)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_93_p3 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14511188 15924021) (.lf 20460506 20460506)) (.spT (.lf 14497017 15893479) (.lf 20434340 20434340))) (.spC (.spT (.lf 25605192 25605192) (.lf 26706317 29265067)) (.spT (.lf 25579774 25579774) (.lf 26680262 29239012)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_93_p4 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14468591 15866338) (.lf 20408374 20408374)) (.spT (.lf 14454448 15835855) (.lf 20382607 20382607))) (.spC (.spT (.lf 25554575 25554575) (.lf 26666953 29211707)) (.spT (.lf 25529594 25529594) (.lf 26653951 29185704)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_93_p5 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14433302 15753561) (.lf 20357037 20357037)) (.spT (.lf 14412128 15724524) (.lf 20331661 20331661))) (.spC (.spT (.lf 25504828 25504828) (.lf 26627896 29150483)) (.spT (.lf 25480276 25480276) (.lf 26588966 29124530)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_93_p6 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14395885 15701549) (.lf 20306479 20306479)) (.spT (.lf 14367850 15674027) (.lf 20281488 20281488))) (.spC (.spT (.lf 25455935 25455935) (.lf 26576040 29087108)) (.spT (.lf 25431805 25431805) (.lf 26563089 29074157)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_93_p7 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14288263 15656350) (.lf 20256687 20256687)) (.spT (.lf 14274336 15626262) (.lf 20232074 20232074))) (.spC (.spT (.lf 25407882 25407882) (.lf 26531123 29026180)) (.spT (.lf 25384165 25384165) (.lf 26518155 29013213)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_93 :
    evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14665570 16068880) (.lf 20621810 20621810)) (.spT (.lf 14651276 16054814) (.lf 20594403 20594403))) (.spC (.spT (.lf 25762420 25762420) (.lf 26824023 29447691)) (.spT (.lf 25735643 25735643) (.lf 26810913 29408360)))) (.spT (.spC (.spT (.lf 14622702 16014498) (.lf 20567208 20567208)) (.spT (.lf 14575159 16000459) (.lf 20540223 20540223))) (.spC (.spT (.lf 25709098 25709098) (.lf 26784794 29383680)) (.spT (.lf 25682782 25682782) (.lf 26771709 29357510))))) (.spC (.spT (.spC (.spT (.lf 14553757 15969837) (.lf 20513445 20513445)) (.spT (.lf 14525359 15941828) (.lf 20486873 20486873))) (.spC (.spT (.lf 25656694 25656694) (.lf 26745475 29326506)) (.spT (.lf 25630831 25630831) (.lf 26719370 29287347)))) (.spT (.spC (.spT (.lf 14511188 15924021) (.lf 20460506 20460506)) (.spT (.lf 14497017 15893479) (.lf 20434340 20434340))) (.spC (.spT (.lf 25605192 25605192) (.lf 26706317 29265067)) (.spT (.lf 25579774 25579774) (.lf 26680262 29239012)))))) (.spC (.spC (.spT (.spC (.spT (.lf 14468591 15866338) (.lf 20408374 20408374)) (.spT (.lf 14454448 15835855) (.lf 20382607 20382607))) (.spC (.spT (.lf 25554575 25554575) (.lf 26666953 29211707)) (.spT (.lf 25529594 25529594) (.lf 26653951 29185704)))) (.spT (.spC (.spT (.lf 14433302 15753561) (.lf 20357037 20357037)) (.spT (.lf 14412128 15724524) (.lf 20331661 20331661))) (.spC (.spT (.lf 25504828 25504828) (.lf 26627896 29150483)) (.spT (.lf 25480276 25480276) (.lf 26588966 29124530))))) (.spC (.spT (.spC (.spT (.lf 14395885 15701549) (.lf 20306479 20306479)) (.spT (.lf 14367850 15674027) (.lf 20281488 20281488))) (.spC (.spT (.lf 25455935 25455935) (.lf 26576040 29087108)) (.spT (.lf 25431805 25431805) (.lf 26563089 29074157)))) (.spT (.spC (.spT (.lf 14288263 15656350) (.lf 20256687 20256687)) (.spT (.lf 14274336 15626262) (.lf 20232074 20232074))) (.spC (.spT (.lf 25407882 25407882) (.lf 26531123 29026180)) (.spT (.lf 25384165 25384165) (.lf 26518155 29013213))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219581588980477229609938583552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219504217728021893342757388288, 0, true⟩) (by decide +kernel) c4_B2a_sub_93_p0 c4_B2a_sub_93_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219658960232932565877119778816, 0, true⟩) (by decide +kernel) c4_B2a_sub_93_p2 c4_B2a_sub_93_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) c4_B2a_sub_93_p4 c4_B2a_sub_93_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) c4_B2a_sub_93_p6 c4_B2a_sub_93_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15957356 15957356) (.lf 21090777 21090777)) (.spT (.lf 15925995 15925995) (.lf 21059699 21059699))) (.spC (.spT (.lf 26224198 26224198) (.lf 27224677 29960416)) (.spT (.lf 26193402 26193402) (.lf 27198065 29933804)))) (.spT (.spC (.spT (.lf 15894858 15894858) (.lf 21028867 21028867)) (.spT (.lf 15863942 15863942) (.lf 20998280 20998280))) (.spC (.spT (.lf 26162876 26162876) (.lf 27171556 29884524)) (.spT (.lf 26132617 26132617) (.lf 27144995 29857963))))) (.spC (.spT (.spC (.spT (.lf 15833244 15833244) (.lf 20967934 20967934)) (.spT (.lf 15802764 15802764) (.lf 20937827 20937827))) (.spC (.spT (.lf 26102623 26102623) (.lf 27118486 29826574)) (.spT (.lf 26072890 26072890) (.lf 27092003 29786850)))) (.spT (.spC (.spT (.lf 15772498 15772498) (.lf 20907957 20907957)) (.spT (.lf 15742444 15742444) (.lf 20878322 20878322))) (.spC (.spT (.lf 26043417 26043417) (.lf 27065572 29753347)) (.spT (.lf 26014200 26014200) (.lf 27039141 29726916)))))) (.spC (.spC (.spT (.spC (.spT (.lf 15712601 15712601) (.lf 20848920 20848920)) (.spT (.lf 14851922 16302435) (.lf 20819748 20819748))) (.spC (.spT (.lf 25985238 25985238) (.lf 27026207 29699735)) (.spT (.lf 25956528 25956528) (.lf 26999840 29660185)))) (.spT (.spC (.spT (.lf 14830177 16277245) (.lf 20790804 20790804)) (.spT (.lf 14815680 16246109) (.lf 20762085 20762085))) (.spC (.spT (.lf 25928068 25928068) (.lf 26973447 29624389)) (.spT (.lf 25899855 25899855) (.lf 26947132 29598074))))) (.spC (.spT (.spC (.spT (.lf 14786828 16214184) (.lf 20733591 20733591)) (.spT (.lf 14765136 16184423) (.lf 20705318 20705318))) (.spC (.spT (.lf 25871887 25871887) (.lf 26924582 29562231)) (.spT (.lf 25844162 25844162) (.lf 26898289 29535938)))) (.spT (.spC (.spT (.lf 14715291 16138047) (.lf 20677265 20677265)) (.spT (.lf 14686634 16109848) (.lf 20649430 20649430))) (.spC (.spT (.lf 25816677 25816677) (.lf 26881452 29508678)) (.spT (.lf 25789430 25789430) (.lf 26855251 29469377))))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14665570 16068880) (.lf 20621810 20621810)) (.spT (.lf 14651276 16054814) (.lf 20594403 20594403))) (.spC (.spT (.lf 25762420 25762420) (.lf 26824023 29447691)) (.spT (.lf 25735643 25735643) (.lf 26810913 29408360)))) (.spT (.spC (.spT (.lf 14622702 16014498) (.lf 20567208 20567208)) (.spT (.lf 14575159 16000459) (.lf 20540223 20540223))) (.spC (.spT (.lf 25709098 25709098) (.lf 26784794 29383680)) (.spT (.lf 25682782 25682782) (.lf 26771709 29357510))))) (.spC (.spT (.spC (.spT (.lf 14553757 15969837) (.lf 20513445 20513445)) (.spT (.lf 14525359 15941828) (.lf 20486873 20486873))) (.spC (.spT (.lf 25656694 25656694) (.lf 26745475 29326506)) (.spT (.lf 25630831 25630831) (.lf 26719370 29287347)))) (.spT (.spC (.spT (.lf 14511188 15924021) (.lf 20460506 20460506)) (.spT (.lf 14497017 15893479) (.lf 20434340 20434340))) (.spC (.spT (.lf 25605192 25605192) (.lf 26706317 29265067)) (.spT (.lf 25579774 25579774) (.lf 26680262 29239012)))))) (.spC (.spC (.spT (.spC (.spT (.lf 14468591 15866338) (.lf 20408374 20408374)) (.spT (.lf 14454448 15835855) (.lf 20382607 20382607))) (.spC (.spT (.lf 25554575 25554575) (.lf 26666953 29211707)) (.spT (.lf 25529594 25529594) (.lf 26653951 29185704)))) (.spT (.spC (.spT (.lf 14433302 15753561) (.lf 20357037 20357037)) (.spT (.lf 14412128 15724524) (.lf 20331661 20331661))) (.spC (.spT (.lf 25504828 25504828) (.lf 26627896 29150483)) (.spT (.lf 25480276 25480276) (.lf 26588966 29124530))))) (.spC (.spT (.spC (.spT (.lf 14395885 15701549) (.lf 20306479 20306479)) (.spT (.lf 14367850 15674027) (.lf 20281488 20281488))) (.spC (.spT (.lf 25455935 25455935) (.lf 26576040 29087108)) (.spT (.lf 25431805 25431805) (.lf 26563089 29074157)))) (.spT (.spC (.spT (.lf 14288263 15656350) (.lf 20256687 20256687)) (.spT (.lf 14274336 15626262) (.lf 20232074 20232074))) (.spC (.spT (.lf 25407882 25407882) (.lf 26531123 29026180)) (.spT (.lf 25384165 25384165) (.lf 26518155 29013213))))))) = true) :=
  ⟨c4_B2a_sub_92, c4_B2a_sub_93⟩
