-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:36:00.886208+00:00
-- url     : https://prove2.me/submissions/aee7734a-4594-4274-9092-881b27406d1d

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_5_p0 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11555712 11555712) (.lf 10901017 16646239)) (.spT (.lf 11517844 11517844) (.lf 10869018 16603574))) (.lf 14563133 22246077)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p1 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11480322 11480322) (.lf 10844282 16561663)) (.spT (.lf 11443142 11443142) (.lf 10817859 16508816))) (.lf 14506412 22160995)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p2 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11406298 11406298) (.lf 10791404 16462932)) (.spT (.lf 11369786 11369786) (.lf 10759789 16415508))) (.lf 14463871 22075997)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p3 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11333603 11333603) (.lf 10738835 16370387)) (.spT (.lf 11297742 11297742) (.lf 10712591 16333646))) (.lf 14407482 21977315)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p4 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11262201 11262201) (.lf 10682772 16287012)) (.spT (.lf 11226975 11226975) (.lf 10661947 16245364))) (.lf 14365571 21893357)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p5 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8800822 13396625) (.lf 10627408 16198773)) (.spT (.lf 8762748 13339513) (.lf 10606447 16156851))) (.lf 14309620 21809430)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p6 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8729366 13300017) (.lf 10591079 16113272)) (.spT (.lf 8703539 13266561) (.lf 10559744 16071493))) (.lf 14260703 21725639)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p7 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8681118 13194180) (.lf 10532541 16033029)) (.spT (.lf 8664129 13158513) (.lf 10511929 15991806))) (.lf 14218985 21649155)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p8 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8644399 13122256) (.lf 10487991 15949097)) (.spT (.lf 8586757 13051275) (.lf 10467666 15913527))) (.lf 14170810 21559710)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p9 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8561625 13057954) (.lf 10437028 15871060)) (.spT (.lf 8545000 13022885) (.lf 10416762 15830528))) (.lf 14129335 21490584)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p10 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8528319 12952016) (.lf 10396427 15794789)) (.spT (.lf 8503455 12919890) (.lf 10366117 15754375))) (.lf 14088048 21407996)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p11 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8486855 12884445) (.lf 10345880 15713397)) (.spT (.lf 8470328 12849659) (.lf 10325733 15673101))) (.lf 14046854 21339340)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p12 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8449635 12813865) (.lf 10300508 15630410)) (.spT (.lf 8413085 12769158) (.lf 10280429 15600292))) (.lf 13998881 21257219)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p13 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8412561 12737085) (.lf 10255313 15561302)) (.spT (.lf 8376156 12702575) (.lf 10235302 15521282))) (.lf 13951057 21188899)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p14 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8339924 12652984) (.lf 10215409 15486163)) (.spT (.lf 8323635 12618613) (.lf 10195457 15446259))) (.lf 13910344 21107313)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_5_p15 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8303333 12589144) (.lf 10170590 15409893)) (.spT (.lf 8287092 12559847) (.lf 10150696 15375079))) (.lf 13869631 21039457)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_5 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11555712 11555712) (.lf 10901017 16646239)) (.spT (.lf 11517844 11517844) (.lf 10869018 16603574))) (.lf 14563133 22246077)) (.spT (.spC (.spT (.lf 11480322 11480322) (.lf 10844282 16561663)) (.spT (.lf 11443142 11443142) (.lf 10817859 16508816))) (.lf 14506412 22160995))) (.spC (.spT (.spC (.spT (.lf 11406298 11406298) (.lf 10791404 16462932)) (.spT (.lf 11369786 11369786) (.lf 10759789 16415508))) (.lf 14463871 22075997)) (.spT (.spC (.spT (.lf 11333603 11333603) (.lf 10738835 16370387)) (.spT (.lf 11297742 11297742) (.lf 10712591 16333646))) (.lf 14407482 21977315)))) (.spC (.spC (.spT (.spC (.spT (.lf 11262201 11262201) (.lf 10682772 16287012)) (.spT (.lf 11226975 11226975) (.lf 10661947 16245364))) (.lf 14365571 21893357)) (.spT (.spC (.spT (.lf 8800822 13396625) (.lf 10627408 16198773)) (.spT (.lf 8762748 13339513) (.lf 10606447 16156851))) (.lf 14309620 21809430))) (.spC (.spT (.spC (.spT (.lf 8729366 13300017) (.lf 10591079 16113272)) (.spT (.lf 8703539 13266561) (.lf 10559744 16071493))) (.lf 14260703 21725639)) (.spT (.spC (.spT (.lf 8681118 13194180) (.lf 10532541 16033029)) (.spT (.lf 8664129 13158513) (.lf 10511929 15991806))) (.lf 14218985 21649155))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8644399 13122256) (.lf 10487991 15949097)) (.spT (.lf 8586757 13051275) (.lf 10467666 15913527))) (.lf 14170810 21559710)) (.spT (.spC (.spT (.lf 8561625 13057954) (.lf 10437028 15871060)) (.spT (.lf 8545000 13022885) (.lf 10416762 15830528))) (.lf 14129335 21490584))) (.spC (.spT (.spC (.spT (.lf 8528319 12952016) (.lf 10396427 15794789)) (.spT (.lf 8503455 12919890) (.lf 10366117 15754375))) (.lf 14088048 21407996)) (.spT (.spC (.spT (.lf 8486855 12884445) (.lf 10345880 15713397)) (.spT (.lf 8470328 12849659) (.lf 10325733 15673101))) (.lf 14046854 21339340)))) (.spC (.spC (.spT (.spC (.spT (.lf 8449635 12813865) (.lf 10300508 15630410)) (.spT (.lf 8413085 12769158) (.lf 10280429 15600292))) (.lf 13998881 21257219)) (.spT (.spC (.spT (.lf 8412561 12737085) (.lf 10255313 15561302)) (.spT (.lf 8376156 12702575) (.lf 10235302 15521282))) (.lf 13951057 21188899))) (.spC (.spT (.spC (.spT (.lf 8339924 12652984) (.lf 10215409 15486163)) (.spT (.lf 8323635 12618613) (.lf 10195457 15446259))) (.lf 13910344 21107313)) (.spT (.spC (.spT (.lf 8303333 12589144) (.lf 10170590 15409893)) (.spT (.lf 8287092 12559847) (.lf 10150696 15375079))) (.lf 13869631 21039457)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩) (by decide +kernel) c4_B5_sub_5_p0 c4_B5_sub_5_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩) (by decide +kernel) c4_B5_sub_5_p2 c4_B5_sub_5_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩) (by decide +kernel) c4_B5_sub_5_p4 c4_B5_sub_5_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩) (by decide +kernel) c4_B5_sub_5_p6 c4_B5_sub_5_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩) (by decide +kernel) c4_B5_sub_5_p8 c4_B5_sub_5_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩) (by decide +kernel) c4_B5_sub_5_p10 c4_B5_sub_5_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) c4_B5_sub_5_p12 c4_B5_sub_5_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) c4_B5_sub_5_p14 c4_B5_sub_5_p15))))

private theorem c4_B5_sub_6_p0 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33116809 52449820) (.lf 33116809 52449820)) (.spC (.lf 32507691 51327759) (.lf 32507691 51327759))) (.spC (.spC (.lf 32005210 50322674) (.lf 32005210 50322674)) (.spC (.lf 31540018 49454316) (.lf 31540018 49454316)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_6_p1 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 30960659 48295719) (.lf 30960659 48295719)) (.spC (.lf 30303193 47040557) (.lf 30303193 47040557))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_6_p2 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 29834013 46063034) (.lf 29834013 46063034)) (.spC (.lf 29428895 45223862) (.lf 29428895 45223862))) (.spC (.spC (.lf 29059406 44484324) (.lf 29059406 44484324)) (.spC (.lf 28833262 43918966) (.lf 28833262 43918966)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_6 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 33116809 52449820) (.lf 33116809 52449820)) (.spC (.lf 32507691 51327759) (.lf 32507691 51327759))) (.spC (.spC (.lf 32005210 50322674) (.lf 32005210 50322674)) (.spC (.lf 31540018 49454316) (.lf 31540018 49454316)))) (.spC (.spC (.lf 30960659 48295719) (.lf 30960659 48295719)) (.spC (.lf 30303193 47040557) (.lf 30303193 47040557)))) (.spC (.spC (.spC (.lf 29834013 46063034) (.lf 29834013 46063034)) (.spC (.lf 29428895 45223862) (.lf 29428895 45223862))) (.spC (.spC (.lf 29059406 44484324) (.lf 29059406 44484324)) (.spC (.lf 28833262 43918966) (.lf 28833262 43918966))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B5_sub_6_p0 c4_B5_sub_6_p1) c4_B5_sub_6_p2)

private theorem c4_B5_sub_7_p0 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 53932269 85711641) (.lf 53932269 85711641)) (.spC (.lf 52991590 83725763) (.lf 52991590 83725763))) (.spC (.spC (.lf 52378541 82188114) (.lf 52378541 82188114)) (.spC (.lf 51870011 80916790) (.lf 51870011 80916790)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_7_p1 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 51477043 79879446) (.lf 51477043 79879446)) (.spC (.lf 51276352 79177030) (.lf 51276352 79177030))) (.spC (.spC (.lf 51076443 78477738) (.lf 51076443 78477738)) (.spC (.lf 50976879 78029699) (.lf 50976879 78029699)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_7 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 53932269 85711641) (.lf 53932269 85711641)) (.spC (.lf 52991590 83725763) (.lf 52991590 83725763))) (.spC (.spC (.lf 52378541 82188114) (.lf 52378541 82188114)) (.spC (.lf 51870011 80916790) (.lf 51870011 80916790)))) (.spC (.spC (.spC (.lf 51477043 79879446) (.lf 51477043 79879446)) (.spC (.lf 51276352 79177030) (.lf 51276352 79177030))) (.spC (.spC (.lf 51076443 78477738) (.lf 51076443 78477738)) (.spC (.lf 50976879 78029699) (.lf 50976879 78029699))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B5_sub_7_p0 c4_B5_sub_7_p1)

private theorem c4_B5_sub_8_p0 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 82359183 131793102) (.lf 96273748 154733331)) (.lf 96086080 154076492)) (.spC (.lf 95432433 152022174) (.lf 95432433 152022174))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_8_p1 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 95060374 150349361) (.lf 95060374 150349361)) (.spC (.lf 94782420 149144892) (.lf 94782420 149144892))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_8_p2 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 94692202 148275776) (.spT (.lf 103300022 103300022) (.lf 94692202 148090830))) (.spC (.spT (.lf 103135776 103135776) (.lf 94692202 147720939)) (.spT (.lf 103002159 103002159) (.lf 94738439 147443520)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_8_p3 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 102895440 102895440) (.lf 94784675 147211886)) (.spT (.lf 102812436 102812436) (.lf 94830957 146980478))) (.spC (.spT (.lf 102750419 102750419) (.lf 94923610 146795261)) (.spT (.lf 102707035 102707035) (.lf 95016354 146609773)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_8 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 82359183 131793102) (.lf 96273748 154733331)) (.lf 96086080 154076492)) (.spC (.lf 95432433 152022174) (.lf 95432433 152022174))) (.spC (.spC (.lf 95060374 150349361) (.lf 95060374 150349361)) (.spC (.lf 94782420 149144892) (.lf 94782420 149144892)))) (.spC (.spC (.spC (.lf 94692202 148275776) (.spT (.lf 103300022 103300022) (.lf 94692202 148090830))) (.spC (.spT (.lf 103135776 103135776) (.lf 94692202 147720939)) (.spT (.lf 103002159 103002159) (.lf 94738439 147443520)))) (.spC (.spC (.spT (.lf 102895440 102895440) (.lf 94784675 147211886)) (.spT (.lf 102812436 102812436) (.lf 94830957 146980478))) (.spC (.spT (.lf 102750419 102750419) (.lf 94923610 146795261)) (.spT (.lf 102707035 102707035) (.lf 95016354 146609773)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B5_sub_8_p0 c4_B5_sub_8_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B5_sub_8_p2 c4_B5_sub_8_p3))

private theorem c4_B5_sub_9_p0 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 151353777 246820419) (.lf 179382254 293067406)) (.spT (.lf 151132284 244613006) (.lf 179119744 290792314))) (.spC (.spT (.lf 151205971 242840932) (.lf 179207076 289042756)) (.spT (.lf 196619320 196619320) (.lf 179557432 287904100)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_9_p1 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 196511345 196511345) (.lf 180081257 287112018)) (.spT (.lf 196576274 196576274) (.lf 180609355 286583920))) (.spC (.spT (.lf 196770356 196770356) (.lf 181314864 286407715)) (.spT (.lf 152872148 239302109) (.lf 182024511 286230303)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_9 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 151353777 246820419) (.lf 179382254 293067406)) (.spT (.lf 151132284 244613006) (.lf 179119744 290792314))) (.spC (.spT (.lf 151205971 242840932) (.lf 179207076 289042756)) (.spT (.lf 196619320 196619320) (.lf 179557432 287904100)))) (.spC (.spC (.spT (.lf 196511345 196511345) (.lf 180081257 287112018)) (.spT (.lf 196576274 196576274) (.lf 180609355 286583920))) (.spC (.spT (.lf 196770356 196770356) (.lf 181314864 286407715)) (.spT (.lf 152872148 239302109) (.lf 182024511 286230303))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B5_sub_9_p0 c4_B5_sub_9_p1)

theorem c4_B5_sub_10 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 288624932 481488822) (.lf 342073994 578365246)) (.spT (.lf 289932993 477807649) (.lf 344421560 574676213))) (.spC (.spT (.lf 292091821 477021755) (.lf 347793052 573479984)) (.spT (.lf 294958276 476075158) (.lf 351206133 573479984)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_11 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 553927695 975749529) (.lf 553927695 975749529)) (.lf 656506898 1180907935)) (.spT (.lf 565399571 972823392) (.lf 670103195 1179613049))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_12 :
    evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 1058191590 2031556679) (.lf 1231350214 2464453239)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11555712 11555712) (.lf 10901017 16646239)) (.spT (.lf 11517844 11517844) (.lf 10869018 16603574))) (.lf 14563133 22246077)) (.spT (.spC (.spT (.lf 11480322 11480322) (.lf 10844282 16561663)) (.spT (.lf 11443142 11443142) (.lf 10817859 16508816))) (.lf 14506412 22160995))) (.spC (.spT (.spC (.spT (.lf 11406298 11406298) (.lf 10791404 16462932)) (.spT (.lf 11369786 11369786) (.lf 10759789 16415508))) (.lf 14463871 22075997)) (.spT (.spC (.spT (.lf 11333603 11333603) (.lf 10738835 16370387)) (.spT (.lf 11297742 11297742) (.lf 10712591 16333646))) (.lf 14407482 21977315)))) (.spC (.spC (.spT (.spC (.spT (.lf 11262201 11262201) (.lf 10682772 16287012)) (.spT (.lf 11226975 11226975) (.lf 10661947 16245364))) (.lf 14365571 21893357)) (.spT (.spC (.spT (.lf 8800822 13396625) (.lf 10627408 16198773)) (.spT (.lf 8762748 13339513) (.lf 10606447 16156851))) (.lf 14309620 21809430))) (.spC (.spT (.spC (.spT (.lf 8729366 13300017) (.lf 10591079 16113272)) (.spT (.lf 8703539 13266561) (.lf 10559744 16071493))) (.lf 14260703 21725639)) (.spT (.spC (.spT (.lf 8681118 13194180) (.lf 10532541 16033029)) (.spT (.lf 8664129 13158513) (.lf 10511929 15991806))) (.lf 14218985 21649155))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8644399 13122256) (.lf 10487991 15949097)) (.spT (.lf 8586757 13051275) (.lf 10467666 15913527))) (.lf 14170810 21559710)) (.spT (.spC (.spT (.lf 8561625 13057954) (.lf 10437028 15871060)) (.spT (.lf 8545000 13022885) (.lf 10416762 15830528))) (.lf 14129335 21490584))) (.spC (.spT (.spC (.spT (.lf 8528319 12952016) (.lf 10396427 15794789)) (.spT (.lf 8503455 12919890) (.lf 10366117 15754375))) (.lf 14088048 21407996)) (.spT (.spC (.spT (.lf 8486855 12884445) (.lf 10345880 15713397)) (.spT (.lf 8470328 12849659) (.lf 10325733 15673101))) (.lf 14046854 21339340)))) (.spC (.spC (.spT (.spC (.spT (.lf 8449635 12813865) (.lf 10300508 15630410)) (.spT (.lf 8413085 12769158) (.lf 10280429 15600292))) (.lf 13998881 21257219)) (.spT (.spC (.spT (.lf 8412561 12737085) (.lf 10255313 15561302)) (.spT (.lf 8376156 12702575) (.lf 10235302 15521282))) (.lf 13951057 21188899))) (.spC (.spT (.spC (.spT (.lf 8339924 12652984) (.lf 10215409 15486163)) (.spT (.lf 8323635 12618613) (.lf 10195457 15446259))) (.lf 13910344 21107313)) (.spT (.spC (.spT (.lf 8303333 12589144) (.lf 10170590 15409893)) (.spT (.lf 8287092 12559847) (.lf 10150696 15375079))) (.lf 13869631 21039457)))))) = true) ∧
    (evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 33116809 52449820) (.lf 33116809 52449820)) (.spC (.lf 32507691 51327759) (.lf 32507691 51327759))) (.spC (.spC (.lf 32005210 50322674) (.lf 32005210 50322674)) (.spC (.lf 31540018 49454316) (.lf 31540018 49454316)))) (.spC (.spC (.lf 30960659 48295719) (.lf 30960659 48295719)) (.spC (.lf 30303193 47040557) (.lf 30303193 47040557)))) (.spC (.spC (.spC (.lf 29834013 46063034) (.lf 29834013 46063034)) (.spC (.lf 29428895 45223862) (.lf 29428895 45223862))) (.spC (.spC (.lf 29059406 44484324) (.lf 29059406 44484324)) (.spC (.lf 28833262 43918966) (.lf 28833262 43918966))))) = true) ∧
    (evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 53932269 85711641) (.lf 53932269 85711641)) (.spC (.lf 52991590 83725763) (.lf 52991590 83725763))) (.spC (.spC (.lf 52378541 82188114) (.lf 52378541 82188114)) (.spC (.lf 51870011 80916790) (.lf 51870011 80916790)))) (.spC (.spC (.spC (.lf 51477043 79879446) (.lf 51477043 79879446)) (.spC (.lf 51276352 79177030) (.lf 51276352 79177030))) (.spC (.spC (.lf 51076443 78477738) (.lf 51076443 78477738)) (.spC (.lf 50976879 78029699) (.lf 50976879 78029699))))) = true) ∧
    (evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 82359183 131793102) (.lf 96273748 154733331)) (.lf 96086080 154076492)) (.spC (.lf 95432433 152022174) (.lf 95432433 152022174))) (.spC (.spC (.lf 95060374 150349361) (.lf 95060374 150349361)) (.spC (.lf 94782420 149144892) (.lf 94782420 149144892)))) (.spC (.spC (.spC (.lf 94692202 148275776) (.spT (.lf 103300022 103300022) (.lf 94692202 148090830))) (.spC (.spT (.lf 103135776 103135776) (.lf 94692202 147720939)) (.spT (.lf 103002159 103002159) (.lf 94738439 147443520)))) (.spC (.spC (.spT (.lf 102895440 102895440) (.lf 94784675 147211886)) (.spT (.lf 102812436 102812436) (.lf 94830957 146980478))) (.spC (.spT (.lf 102750419 102750419) (.lf 94923610 146795261)) (.spT (.lf 102707035 102707035) (.lf 95016354 146609773)))))) = true) ∧
    (evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 151353777 246820419) (.lf 179382254 293067406)) (.spT (.lf 151132284 244613006) (.lf 179119744 290792314))) (.spC (.spT (.lf 151205971 242840932) (.lf 179207076 289042756)) (.spT (.lf 196619320 196619320) (.lf 179557432 287904100)))) (.spC (.spC (.spT (.lf 196511345 196511345) (.lf 180081257 287112018)) (.spT (.lf 196576274 196576274) (.lf 180609355 286583920))) (.spC (.spT (.lf 196770356 196770356) (.lf 181314864 286407715)) (.spT (.lf 152872148 239302109) (.lf 182024511 286230303))))) = true) ∧
    (evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 288624932 481488822) (.lf 342073994 578365246)) (.spT (.lf 289932993 477807649) (.lf 344421560 574676213))) (.spC (.spT (.lf 292091821 477021755) (.lf 347793052 573479984)) (.spT (.lf 294958276 476075158) (.lf 351206133 573479984)))) = true) ∧
    (evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 553927695 975749529) (.lf 553927695 975749529)) (.lf 656506898 1180907935)) (.spT (.lf 565399571 972823392) (.lf 670103195 1179613049))) = true) ∧
    (evalC4Tree fn4_B5_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 1058191590 2031556679) (.lf 1231350214 2464453239)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) :=
  ⟨c4_B5_sub_5, c4_B5_sub_6, c4_B5_sub_7, c4_B5_sub_8, c4_B5_sub_9, c4_B5_sub_10, c4_B5_sub_11, c4_B5_sub_12, c4_B5_bot_s0_2⟩
