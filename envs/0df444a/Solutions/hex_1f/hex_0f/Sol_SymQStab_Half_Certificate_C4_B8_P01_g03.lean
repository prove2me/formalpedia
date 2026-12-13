-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:35:56.784862+00:00
-- url     : https://prove2.me/submissions/165c0dc0-6ea4-4279-89d2-fa3b6ffa1e22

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

private theorem c4_B8_sub_47_p0 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 14593608 22710351) (.lf 16981654 26425087)) (.spT (.lf 14565133 22585124) (.lf 16948519 26358817))) (.lf 21769734 33891866)) (.spT (.spT (.lf 14486134 22448878) (.lf 16856592 26267950)) (.lf 21684862 33722121))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p1 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14385116 22353800) (.lf 16815478 26097871)) (.spT (.lf 14315081 22224668) (.lf 16733611 25950511))) (.lf 21568782 33479393)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p2 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14266106 22110893) (.lf 16676361 25823989)) (.spT (.lf 14196583 21982704) (.lf 16595092 25677705))) (.lf 21411188 33153946)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p3 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14088100 21863273) (.lf 16543824 25546859)) (.spT (.lf 14084022 21752659) (.lf 16463514 25418363))) (.lf 21265392 32862354)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p4 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14000278 21638450) (.lf 16365622 25282358)) (.spT (.lf 13905038 21504194) (.lf 16254291 25123314))) (.lf 21056776 32552433)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p5 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13823932 21391604) (.lf 16159482 24989614)) (.spT (.lf 13680337 21169012) (.lf 16064982 24871489))) (.lf 20852341 32296890)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p6 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13613283 21148103) (.lf 15986240 24769986)) (.spT (.lf 13560313 21045565) (.lf 15924037 24715558))) (.lf 20588654 31891553)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p7 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13454785 20871752) (.lf 15800114 24513184)) (.spT (.lf 13362809 20788214) (.lf 15692106 24343457))) (.lf 20428431 31741344)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p8 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13349830 20786620) (.lf 15676864 24399648)) (.spT (.lf 13245534 20615824) (.lf 15554389 24200625))) (.lf 20269077 31571423)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p9 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13163762 20496846) (.lf 15458363 24059516)) (.spT (.lf 13112541 20450560) (.lf 15398214 23999367))) (.lf 20111952 31414299)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p10 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13001008 20232111) (.lf 15337594 23946685)) (.spT (.lf 12959673 20238613) (.lf 15218698 23746048))) (.lf 19877483 31052242)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p11 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12849833 20068328) (.lf 15159250 23680493)) (.spT (.lf 12799834 19979158) (.lf 15100265 23636254))) (.lf 19722795 30878218)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p12 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12691620 19820684) (.lf 15041920 23581164)) (.spT (.lf 12709839 19878986) (.lf 14925316 23377107))) (.lf 19494290 30535167)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p13 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12602117 19719386) (.lf 14867014 23319990)) (.spT (.lf 12540823 19642895) (.lf 14794703 23225987))) (.lf 19342583 30364497)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p14 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12479429 19566423) (.lf 14722276 23131974)) (.spT (.lf 12463765 19565528) (.lf 14636348 22995922))) (.lf 19154273 30100738)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_47_p15 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12358223 19386382) (.lf 14579286 22917303)) (.spT (.lf 12297997 19304121) (.lf 14508237 22817834))) (.lf 19005213 29895780)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_47 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14593608 22710351) (.lf 16981654 26425087)) (.spT (.lf 14565133 22585124) (.lf 16948519 26358817))) (.lf 21769734 33891866)) (.spT (.spT (.lf 14486134 22448878) (.lf 16856592 26267950)) (.lf 21684862 33722121))) (.spT (.spC (.spT (.lf 14385116 22353800) (.lf 16815478 26097871)) (.spT (.lf 14315081 22224668) (.lf 16733611 25950511))) (.lf 21568782 33479393))) (.spC (.spT (.spC (.spT (.lf 14266106 22110893) (.lf 16676361 25823989)) (.spT (.lf 14196583 21982704) (.lf 16595092 25677705))) (.lf 21411188 33153946)) (.spT (.spC (.spT (.lf 14088100 21863273) (.lf 16543824 25546859)) (.spT (.lf 14084022 21752659) (.lf 16463514 25418363))) (.lf 21265392 32862354)))) (.spC (.spC (.spT (.spC (.spT (.lf 14000278 21638450) (.lf 16365622 25282358)) (.spT (.lf 13905038 21504194) (.lf 16254291 25123314))) (.lf 21056776 32552433)) (.spT (.spC (.spT (.lf 13823932 21391604) (.lf 16159482 24989614)) (.spT (.lf 13680337 21169012) (.lf 16064982 24871489))) (.lf 20852341 32296890))) (.spC (.spT (.spC (.spT (.lf 13613283 21148103) (.lf 15986240 24769986)) (.spT (.lf 13560313 21045565) (.lf 15924037 24715558))) (.lf 20588654 31891553)) (.spT (.spC (.spT (.lf 13454785 20871752) (.lf 15800114 24513184)) (.spT (.lf 13362809 20788214) (.lf 15692106 24343457))) (.lf 20428431 31741344))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13349830 20786620) (.lf 15676864 24399648)) (.spT (.lf 13245534 20615824) (.lf 15554389 24200625))) (.lf 20269077 31571423)) (.spT (.spC (.spT (.lf 13163762 20496846) (.lf 15458363 24059516)) (.spT (.lf 13112541 20450560) (.lf 15398214 23999367))) (.lf 20111952 31414299))) (.spC (.spT (.spC (.spT (.lf 13001008 20232111) (.lf 15337594 23946685)) (.spT (.lf 12959673 20238613) (.lf 15218698 23746048))) (.lf 19877483 31052242)) (.spT (.spC (.spT (.lf 12849833 20068328) (.lf 15159250 23680493)) (.spT (.lf 12799834 19979158) (.lf 15100265 23636254))) (.lf 19722795 30878218)))) (.spC (.spC (.spT (.spC (.spT (.lf 12691620 19820684) (.lf 15041920 23581164)) (.spT (.lf 12709839 19878986) (.lf 14925316 23377107))) (.lf 19494290 30535167)) (.spT (.spC (.spT (.lf 12602117 19719386) (.lf 14867014 23319990)) (.spT (.lf 12540823 19642895) (.lf 14794703 23225987))) (.lf 19342583 30364497))) (.spC (.spT (.spC (.spT (.lf 12479429 19566423) (.lf 14722276 23131974)) (.spT (.lf 12463765 19565528) (.lf 14636348 22995922))) (.lf 19154273 30100738)) (.spT (.spC (.spT (.lf 12358223 19386382) (.lf 14579286 22917303)) (.spT (.lf 12297997 19304121) (.lf 14508237 22817834))) (.lf 19005213 29895780)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) c4_B8_sub_47_p0 c4_B8_sub_47_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) c4_B8_sub_47_p2 c4_B8_sub_47_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) c4_B8_sub_47_p4 c4_B8_sub_47_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) c4_B8_sub_47_p6 c4_B8_sub_47_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B8_sub_47_p8 c4_B8_sub_47_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B8_sub_47_p10 c4_B8_sub_47_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) c4_B8_sub_47_p12 c4_B8_sub_47_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) c4_B8_sub_47_p14 c4_B8_sub_47_p15))))

private theorem c4_B8_sub_48_p0 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12258121 19214610) (.lf 14461193 22716930)) (.spT (.lf 12216202 19134747) (.lf 14411741 22625090))) (.lf 18897316 29691111)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p1 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12124374 19049752) (.lf 14369629 22529896)) (.spT (.lf 12088784 18968575) (.lf 14327448 22438504))) (.lf 18805224 29470090)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p2 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12050803 18882270) (.lf 14282434 22341296)) (.spT (.lf 12015601 18753304) (.lf 14240713 22257855))) (.lf 18695500 29268667)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p3 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11980445 18672680) (.lf 14199046 22166977)) (.spT (.lf 11945381 18592865) (.lf 14157488 22076934))) (.lf 18622613 29050006)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p4 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11910390 18518217) (.lf 14116017 21992081)) (.spT (.lf 11887127 18442291) (.lf 14088447 21909370))) (.lf 18531797 28869115)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p5 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11837626 18370471) (.lf 14029779 21823112)) (.spT (.lf 11808838 18296981) (.lf 13995660 21741226))) (.lf 18441486 28670431)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p6 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11774376 18218119) (.lf 13954816 21652312)) (.spT (.lf 11685647 18146658) (.lf 13914072 21570824))) (.lf 18351877 28473150)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p7 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11651450 18072361) (.lf 13873355 21486507)) (.spT (.lf 11623046 18006278) (.lf 13839534 21412101))) (.lf 18280330 28294282)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p8 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11589908 17927119) (.lf 13800077 21323232)) (.spT (.lf 11555986 17815993) (.lf 13759686 21255914))) (.lf 18192644 28118546)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p9 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11526159 17794759) (.lf 13724171 21172192)) (.spT (.lf 11498074 17675939) (.lf 13690730 21098622))) (.lf 18121648 27941057)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p10 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11462825 17610372) (.lf 13648759 21022562)) (.spT (.lf 11434922 17538939) (.lf 13615535 20942822))) (.lf 18051170 27782523)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p11 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11380490 17470596) (.lf 13582310 20866173)) (.spT (.lf 11352787 17412735) (.lf 13549247 20800047))) (.lf 17963287 27589181)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p12 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11325080 17349682) (.lf 13516180 20728727)) (.spT (.lf 11271151 17285461) (.lf 13483246 20656272))) (.lf 17893249 27449310)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p13 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11238189 17220464) (.lf 13443815 20581417)) (.spT (.lf 11216239 17154820) (.lf 13417557 20509209))) (.lf 17832210 27283632)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p14 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11188901 17101834) (.lf 13384853 20448047)) (.spT (.lf 11156121 17033210) (.lf 13345640 20369620))) (.lf 17754002 27135936)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_48_p15 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11125455 16974724) (.lf 13308956 20301963)) (.spT (.lf 11103789 16916408) (.lf 13283038 20237168))) (.lf 17693438 26980199)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_48 :
    evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12258121 19214610) (.lf 14461193 22716930)) (.spT (.lf 12216202 19134747) (.lf 14411741 22625090))) (.lf 18897316 29691111)) (.spT (.spC (.spT (.lf 12124374 19049752) (.lf 14369629 22529896)) (.spT (.lf 12088784 18968575) (.lf 14327448 22438504))) (.lf 18805224 29470090))) (.spC (.spT (.spC (.spT (.lf 12050803 18882270) (.lf 14282434 22341296)) (.spT (.lf 12015601 18753304) (.lf 14240713 22257855))) (.lf 18695500 29268667)) (.spT (.spC (.spT (.lf 11980445 18672680) (.lf 14199046 22166977)) (.spT (.lf 11945381 18592865) (.lf 14157488 22076934))) (.lf 18622613 29050006)))) (.spC (.spC (.spT (.spC (.spT (.lf 11910390 18518217) (.lf 14116017 21992081)) (.spT (.lf 11887127 18442291) (.lf 14088447 21909370))) (.lf 18531797 28869115)) (.spT (.spC (.spT (.lf 11837626 18370471) (.lf 14029779 21823112)) (.spT (.lf 11808838 18296981) (.lf 13995660 21741226))) (.lf 18441486 28670431))) (.spC (.spT (.spC (.spT (.lf 11774376 18218119) (.lf 13954816 21652312)) (.spT (.lf 11685647 18146658) (.lf 13914072 21570824))) (.lf 18351877 28473150)) (.spT (.spC (.spT (.lf 11651450 18072361) (.lf 13873355 21486507)) (.spT (.lf 11623046 18006278) (.lf 13839534 21412101))) (.lf 18280330 28294282))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11589908 17927119) (.lf 13800077 21323232)) (.spT (.lf 11555986 17815993) (.lf 13759686 21255914))) (.lf 18192644 28118546)) (.spT (.spC (.spT (.lf 11526159 17794759) (.lf 13724171 21172192)) (.spT (.lf 11498074 17675939) (.lf 13690730 21098622))) (.lf 18121648 27941057))) (.spC (.spT (.spC (.spT (.lf 11462825 17610372) (.lf 13648759 21022562)) (.spT (.lf 11434922 17538939) (.lf 13615535 20942822))) (.lf 18051170 27782523)) (.spT (.spC (.spT (.lf 11380490 17470596) (.lf 13582310 20866173)) (.spT (.lf 11352787 17412735) (.lf 13549247 20800047))) (.lf 17963287 27589181)))) (.spC (.spC (.spT (.spC (.spT (.lf 11325080 17349682) (.lf 13516180 20728727)) (.spT (.lf 11271151 17285461) (.lf 13483246 20656272))) (.lf 17893249 27449310)) (.spT (.spC (.spT (.lf 11238189 17220464) (.lf 13443815 20581417)) (.spT (.lf 11216239 17154820) (.lf 13417557 20509209))) (.lf 17832210 27283632))) (.spC (.spT (.spC (.spT (.lf 11188901 17101834) (.lf 13384853 20448047)) (.spT (.lf 11156121 17033210) (.lf 13345640 20369620))) (.lf 17754002 27135936)) (.spT (.spC (.spT (.lf 11125455 16974724) (.lf 13308956 20301963)) (.spT (.lf 11103789 16916408) (.lf 13283038 20237168))) (.lf 17693438 26980199)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) c4_B8_sub_48_p0 c4_B8_sub_48_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) c4_B8_sub_48_p2 c4_B8_sub_48_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) c4_B8_sub_48_p4 c4_B8_sub_48_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) c4_B8_sub_48_p6 c4_B8_sub_48_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B8_sub_48_p8 c4_B8_sub_48_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) c4_B8_sub_48_p10 c4_B8_sub_48_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) c4_B8_sub_48_p12 c4_B8_sub_48_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) c4_B8_sub_48_p14 c4_B8_sub_48_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14593608 22710351) (.lf 16981654 26425087)) (.spT (.lf 14565133 22585124) (.lf 16948519 26358817))) (.lf 21769734 33891866)) (.spT (.spT (.lf 14486134 22448878) (.lf 16856592 26267950)) (.lf 21684862 33722121))) (.spT (.spC (.spT (.lf 14385116 22353800) (.lf 16815478 26097871)) (.spT (.lf 14315081 22224668) (.lf 16733611 25950511))) (.lf 21568782 33479393))) (.spC (.spT (.spC (.spT (.lf 14266106 22110893) (.lf 16676361 25823989)) (.spT (.lf 14196583 21982704) (.lf 16595092 25677705))) (.lf 21411188 33153946)) (.spT (.spC (.spT (.lf 14088100 21863273) (.lf 16543824 25546859)) (.spT (.lf 14084022 21752659) (.lf 16463514 25418363))) (.lf 21265392 32862354)))) (.spC (.spC (.spT (.spC (.spT (.lf 14000278 21638450) (.lf 16365622 25282358)) (.spT (.lf 13905038 21504194) (.lf 16254291 25123314))) (.lf 21056776 32552433)) (.spT (.spC (.spT (.lf 13823932 21391604) (.lf 16159482 24989614)) (.spT (.lf 13680337 21169012) (.lf 16064982 24871489))) (.lf 20852341 32296890))) (.spC (.spT (.spC (.spT (.lf 13613283 21148103) (.lf 15986240 24769986)) (.spT (.lf 13560313 21045565) (.lf 15924037 24715558))) (.lf 20588654 31891553)) (.spT (.spC (.spT (.lf 13454785 20871752) (.lf 15800114 24513184)) (.spT (.lf 13362809 20788214) (.lf 15692106 24343457))) (.lf 20428431 31741344))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13349830 20786620) (.lf 15676864 24399648)) (.spT (.lf 13245534 20615824) (.lf 15554389 24200625))) (.lf 20269077 31571423)) (.spT (.spC (.spT (.lf 13163762 20496846) (.lf 15458363 24059516)) (.spT (.lf 13112541 20450560) (.lf 15398214 23999367))) (.lf 20111952 31414299))) (.spC (.spT (.spC (.spT (.lf 13001008 20232111) (.lf 15337594 23946685)) (.spT (.lf 12959673 20238613) (.lf 15218698 23746048))) (.lf 19877483 31052242)) (.spT (.spC (.spT (.lf 12849833 20068328) (.lf 15159250 23680493)) (.spT (.lf 12799834 19979158) (.lf 15100265 23636254))) (.lf 19722795 30878218)))) (.spC (.spC (.spT (.spC (.spT (.lf 12691620 19820684) (.lf 15041920 23581164)) (.spT (.lf 12709839 19878986) (.lf 14925316 23377107))) (.lf 19494290 30535167)) (.spT (.spC (.spT (.lf 12602117 19719386) (.lf 14867014 23319990)) (.spT (.lf 12540823 19642895) (.lf 14794703 23225987))) (.lf 19342583 30364497))) (.spC (.spT (.spC (.spT (.lf 12479429 19566423) (.lf 14722276 23131974)) (.spT (.lf 12463765 19565528) (.lf 14636348 22995922))) (.lf 19154273 30100738)) (.spT (.spC (.spT (.lf 12358223 19386382) (.lf 14579286 22917303)) (.spT (.lf 12297997 19304121) (.lf 14508237 22817834))) (.lf 19005213 29895780)))))) = true) ∧
    (evalC4Tree fn4_B8_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12258121 19214610) (.lf 14461193 22716930)) (.spT (.lf 12216202 19134747) (.lf 14411741 22625090))) (.lf 18897316 29691111)) (.spT (.spC (.spT (.lf 12124374 19049752) (.lf 14369629 22529896)) (.spT (.lf 12088784 18968575) (.lf 14327448 22438504))) (.lf 18805224 29470090))) (.spC (.spT (.spC (.spT (.lf 12050803 18882270) (.lf 14282434 22341296)) (.spT (.lf 12015601 18753304) (.lf 14240713 22257855))) (.lf 18695500 29268667)) (.spT (.spC (.spT (.lf 11980445 18672680) (.lf 14199046 22166977)) (.spT (.lf 11945381 18592865) (.lf 14157488 22076934))) (.lf 18622613 29050006)))) (.spC (.spC (.spT (.spC (.spT (.lf 11910390 18518217) (.lf 14116017 21992081)) (.spT (.lf 11887127 18442291) (.lf 14088447 21909370))) (.lf 18531797 28869115)) (.spT (.spC (.spT (.lf 11837626 18370471) (.lf 14029779 21823112)) (.spT (.lf 11808838 18296981) (.lf 13995660 21741226))) (.lf 18441486 28670431))) (.spC (.spT (.spC (.spT (.lf 11774376 18218119) (.lf 13954816 21652312)) (.spT (.lf 11685647 18146658) (.lf 13914072 21570824))) (.lf 18351877 28473150)) (.spT (.spC (.spT (.lf 11651450 18072361) (.lf 13873355 21486507)) (.spT (.lf 11623046 18006278) (.lf 13839534 21412101))) (.lf 18280330 28294282))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11589908 17927119) (.lf 13800077 21323232)) (.spT (.lf 11555986 17815993) (.lf 13759686 21255914))) (.lf 18192644 28118546)) (.spT (.spC (.spT (.lf 11526159 17794759) (.lf 13724171 21172192)) (.spT (.lf 11498074 17675939) (.lf 13690730 21098622))) (.lf 18121648 27941057))) (.spC (.spT (.spC (.spT (.lf 11462825 17610372) (.lf 13648759 21022562)) (.spT (.lf 11434922 17538939) (.lf 13615535 20942822))) (.lf 18051170 27782523)) (.spT (.spC (.spT (.lf 11380490 17470596) (.lf 13582310 20866173)) (.spT (.lf 11352787 17412735) (.lf 13549247 20800047))) (.lf 17963287 27589181)))) (.spC (.spC (.spT (.spC (.spT (.lf 11325080 17349682) (.lf 13516180 20728727)) (.spT (.lf 11271151 17285461) (.lf 13483246 20656272))) (.lf 17893249 27449310)) (.spT (.spC (.spT (.lf 11238189 17220464) (.lf 13443815 20581417)) (.spT (.lf 11216239 17154820) (.lf 13417557 20509209))) (.lf 17832210 27283632))) (.spC (.spT (.spC (.spT (.lf 11188901 17101834) (.lf 13384853 20448047)) (.spT (.lf 11156121 17033210) (.lf 13345640 20369620))) (.lf 17754002 27135936)) (.spT (.spC (.spT (.lf 11125455 16974724) (.lf 13308956 20301963)) (.spT (.lf 11103789 16916408) (.lf 13283038 20237168))) (.lf 17693438 26980199)))))) = true) :=
  ⟨c4_B8_sub_47, c4_B8_sub_48⟩
