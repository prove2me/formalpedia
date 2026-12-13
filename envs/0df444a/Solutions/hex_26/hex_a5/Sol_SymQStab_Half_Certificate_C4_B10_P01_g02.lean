-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:24:16.495029+00:00
-- url     : https://prove2.me/submissions/49e0544d-479e-4aa3-aa31-375f419dc486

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
import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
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

private theorem c4_B10_sub_48_p0 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11461436 19250479) (.lf 13583924 22752585)) (.spT (.lf 11433427 19166088) (.lf 13550728 22659635))) (.lf 17759612 29735730)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p1 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11394486 19080129) (.lf 13504576 22561777)) (.spT (.lf 11361039 18997852) (.lf 13464935 22469280))) (.lf 17673148 29510925)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p2 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11338849 18910971) (.lf 13438635 22375619)) (.spT (.lf 11294470 18832485) (.lf 13386038 22283573))) (.lf 17586853 29303984)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p3 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11255930 18750791) (.lf 13340362 22190103)) (.spT (.lf 11234074 18666807) (.lf 13314458 22099440))) (.lf 17501230 29098490)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p4 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11201178 18583488) (.lf 13275470 22006070)) (.spT (.lf 11168553 18516124) (.lf 13236804 21928737))) (.lf 17416099 28893742)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p5 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11146644 18438879) (.lf 13210838 21844798)) (.spT (.lf 11103357 18362324) (.lf 13159534 21755016))) (.lf 17331308 28673285)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p6 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11070848 18281411) (.lf 13121005 21664170)) (.spT (.lf 11043899 18206601) (.lf 13089065 21581125))) (.lf 17263739 28504362)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p7 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10914940 18037449) (.lf 13057125 21505748)) (.spT (.lf 10933881 18009362) (.lf 13018946 21416665))) (.lf 17196434 28319274)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p8 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10902412 17939356) (.lf 12981477 21336852)) (.spT (.lf 10870472 17822686) (.lf 12943446 21260789))) (.lf 17130197 28136811)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p9 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10843984 17750300) (.lf 12911907 21180026)) (.spT (.lf 10817497 17726991) (.lf 12880368 21098025))) (.lf 17046716 27953154)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p10 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10785815 17612259) (.lf 12842644 21023586)) (.spT (.lf 10714659 17543605) (.lf 12817537 20948263))) (.lf 16963561 27769951)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p11 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10683330 17470756) (.lf 12780058 20865459)) (.spT (.lf 10651939 17405627) (.lf 12742507 20790355))) (.lf 16913960 27604614)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p12 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10628431 17339792) (.lf 12714385 20717051)) (.spT (.lf 10607713 17278219) (.lf 12689601 20648894))) (.lf 16831802 27439652)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p13 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10581861 17216372) (.lf 12658674 20578833)) (.spT (.lf 10556039 17150442) (.lf 12627785 20504697))) (.lf 16782586 27275600)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p14 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10525113 17090536) (.lf 12590789 20434965)) (.spT (.lf 10504536 17023229) (.lf 12566174 20361118))) (.lf 16717061 27111739)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_48_p15 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10480754 16964927) (.lf 12537724 20295260)) (.spT (.lf 10460343 16910372) (.lf 12513308 20234220))) (.lf 16668133 26964955)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_48 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11461436 19250479) (.lf 13583924 22752585)) (.spT (.lf 11433427 19166088) (.lf 13550728 22659635))) (.lf 17759612 29735730)) (.spT (.spC (.spT (.lf 11394486 19080129) (.lf 13504576 22561777)) (.spT (.lf 11361039 18997852) (.lf 13464935 22469280))) (.lf 17673148 29510925))) (.spC (.spT (.spC (.spT (.lf 11338849 18910971) (.lf 13438635 22375619)) (.spT (.lf 11294470 18832485) (.lf 13386038 22283573))) (.lf 17586853 29303984)) (.spT (.spC (.spT (.lf 11255930 18750791) (.lf 13340362 22190103)) (.spT (.lf 11234074 18666807) (.lf 13314458 22099440))) (.lf 17501230 29098490)))) (.spC (.spC (.spT (.spC (.spT (.lf 11201178 18583488) (.lf 13275470 22006070)) (.spT (.lf 11168553 18516124) (.lf 13236804 21928737))) (.lf 17416099 28893742)) (.spT (.spC (.spT (.lf 11146644 18438879) (.lf 13210838 21844798)) (.spT (.lf 11103357 18362324) (.lf 13159534 21755016))) (.lf 17331308 28673285))) (.spC (.spT (.spC (.spT (.lf 11070848 18281411) (.lf 13121005 21664170)) (.spT (.lf 11043899 18206601) (.lf 13089065 21581125))) (.lf 17263739 28504362)) (.spT (.spC (.spT (.lf 10914940 18037449) (.lf 13057125 21505748)) (.spT (.lf 10933881 18009362) (.lf 13018946 21416665))) (.lf 17196434 28319274))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10902412 17939356) (.lf 12981477 21336852)) (.spT (.lf 10870472 17822686) (.lf 12943446 21260789))) (.lf 17130197 28136811)) (.spT (.spC (.spT (.lf 10843984 17750300) (.lf 12911907 21180026)) (.spT (.lf 10817497 17726991) (.lf 12880368 21098025))) (.lf 17046716 27953154))) (.spC (.spT (.spC (.spT (.lf 10785815 17612259) (.lf 12842644 21023586)) (.spT (.lf 10714659 17543605) (.lf 12817537 20948263))) (.lf 16963561 27769951)) (.spT (.spC (.spT (.lf 10683330 17470756) (.lf 12780058 20865459)) (.spT (.lf 10651939 17405627) (.lf 12742507 20790355))) (.lf 16913960 27604614)))) (.spC (.spC (.spT (.spC (.spT (.lf 10628431 17339792) (.lf 12714385 20717051)) (.spT (.lf 10607713 17278219) (.lf 12689601 20648894))) (.lf 16831802 27439652)) (.spT (.spC (.spT (.lf 10581861 17216372) (.lf 12658674 20578833)) (.spT (.lf 10556039 17150442) (.lf 12627785 20504697))) (.lf 16782586 27275600))) (.spC (.spT (.spC (.spT (.lf 10525113 17090536) (.lf 12590789 20434965)) (.spT (.lf 10504536 17023229) (.lf 12566174 20361118))) (.lf 16717061 27111739)) (.spT (.spC (.spT (.lf 10480754 16964927) (.lf 12537724 20295260)) (.spT (.lf 10460343 16910372) (.lf 12513308 20234220))) (.lf 16668133 26964955)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) c4_B10_sub_48_p0 c4_B10_sub_48_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) c4_B10_sub_48_p2 c4_B10_sub_48_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) c4_B10_sub_48_p4 c4_B10_sub_48_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) c4_B10_sub_48_p6 c4_B10_sub_48_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B10_sub_48_p8 c4_B10_sub_48_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) c4_B10_sub_48_p10 c4_B10_sub_48_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) c4_B10_sub_48_p12 c4_B10_sub_48_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) c4_B10_sub_48_p14 c4_B10_sub_48_p15))))

private theorem c4_B10_sub_49_p0 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10436822 16839934) (.lf 12485170 20156308)) (.spT (.lf 10406334 16782759) (.lf 12448699 20089445))) (.lf 16598265 26798045)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p1 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10386009 16724266) (.lf 12424385 20024493)) (.spT (.lf 10365764 16670151) (.lf 12400166 19963945))) (.lf 16533555 26652446)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p2 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10340560 16613238) (.lf 12370016 19899023)) (.spT (.lf 10315327 16548811) (.lf 12339830 19826578))) (.lf 16485305 26507634)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p3 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10247091 16452161) (.lf 12315753 19771641)) (.spT (.lf 10217041 16395682) (.lf 12279636 19705428))) (.lf 16437055 26378969)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p4 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10203597 16337554) (.lf 12263478 19642944)) (.spT (.lf 10178783 16285945) (.lf 12233654 19583297))) (.lf 16372956 26234810)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p5 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10153939 16229171) (.lf 12203796 19518475)) (.spT (.lf 10134146 16176110) (.lf 12180007 19459002))) (.lf 16325035 26091048)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p6 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10066851 16077642) (.lf 12156197 19401602)) (.spT (.lf 10047218 16024855) (.lf 12132489 19342332))) (.lf 16269291 25963586)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p7 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10027613 15969034) (.lf 12108816 19280038)) (.spT (.lf 10008038 15922311) (.lf 12085177 19226852))) (.lf 16221696 25828735)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p8 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9988574 15869993) (.lf 12061675 19168107)) (.spT (.lf 9969065 15817540) (.lf 12038117 19109213))) (.lf 16166433 25694494)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p9 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9950762 15774046) (.lf 12016015 19059675)) (.spT (.lf 9926563 15717748) (.lf 11986793 18995387))) (.lf 16127003 25576204)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p10 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9907111 15673009) (.lf 11963304 18944225)) (.spT (.lf 9887818 15621136) (.lf 11940007 18885981))) (.lf 16071893 25450134)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p11 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9868525 15577059) (.lf 11916709 18835534)) (.spT (.lf 9854083 15523698) (.lf 11899270 18777404))) (.lf 16040533 25340375)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p12 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9834897 15481920) (.lf 11876102 18729291)) (.spT (.lf 9815697 15430299) (.lf 11852917 18671331))) (.lf 15993675 25215130)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p13 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9796568 15385069) (.lf 11829818 18619785)) (.spT (.lf 9782210 15343577) (.lf 11812481 18573552))) (.lf 15946910 25098217)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p14 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9763114 15296335) (.lf 11789420 18520005)) (.spT (.lf 9744027 15250778) (.lf 11766372 18468145))) (.lf 15900220 24973707)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_49_p15 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9725014 15207170) (.lf 11743413 18418260)) (.spT (.lf 9705964 15155951) (.lf 11720409 18360750))) (.lf 15869196 24865120)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_49 :
    evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10436822 16839934) (.lf 12485170 20156308)) (.spT (.lf 10406334 16782759) (.lf 12448699 20089445))) (.lf 16598265 26798045)) (.spT (.spC (.spT (.lf 10386009 16724266) (.lf 12424385 20024493)) (.spT (.lf 10365764 16670151) (.lf 12400166 19963945))) (.lf 16533555 26652446))) (.spC (.spT (.spC (.spT (.lf 10340560 16613238) (.lf 12370016 19899023)) (.spT (.lf 10315327 16548811) (.lf 12339830 19826578))) (.lf 16485305 26507634)) (.spT (.spC (.spT (.lf 10247091 16452161) (.lf 12315753 19771641)) (.spT (.lf 10217041 16395682) (.lf 12279636 19705428))) (.lf 16437055 26378969)))) (.spC (.spC (.spT (.spC (.spT (.lf 10203597 16337554) (.lf 12263478 19642944)) (.spT (.lf 10178783 16285945) (.lf 12233654 19583297))) (.lf 16372956 26234810)) (.spT (.spC (.spT (.lf 10153939 16229171) (.lf 12203796 19518475)) (.spT (.lf 10134146 16176110) (.lf 12180007 19459002))) (.lf 16325035 26091048))) (.spC (.spT (.spC (.spT (.lf 10066851 16077642) (.lf 12156197 19401602)) (.spT (.lf 10047218 16024855) (.lf 12132489 19342332))) (.lf 16269291 25963586)) (.spT (.spC (.spT (.lf 10027613 15969034) (.lf 12108816 19280038)) (.spT (.lf 10008038 15922311) (.lf 12085177 19226852))) (.lf 16221696 25828735))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9988574 15869993) (.lf 12061675 19168107)) (.spT (.lf 9969065 15817540) (.lf 12038117 19109213))) (.lf 16166433 25694494)) (.spT (.spC (.spT (.lf 9950762 15774046) (.lf 12016015 19059675)) (.spT (.lf 9926563 15717748) (.lf 11986793 18995387))) (.lf 16127003 25576204))) (.spC (.spT (.spC (.spT (.lf 9907111 15673009) (.lf 11963304 18944225)) (.spT (.lf 9887818 15621136) (.lf 11940007 18885981))) (.lf 16071893 25450134)) (.spT (.spC (.spT (.lf 9868525 15577059) (.lf 11916709 18835534)) (.spT (.lf 9854083 15523698) (.lf 11899270 18777404))) (.lf 16040533 25340375)))) (.spC (.spC (.spT (.spC (.spT (.lf 9834897 15481920) (.lf 11876102 18729291)) (.spT (.lf 9815697 15430299) (.lf 11852917 18671331))) (.lf 15993675 25215130)) (.spT (.spC (.spT (.lf 9796568 15385069) (.lf 11829818 18619785)) (.spT (.lf 9782210 15343577) (.lf 11812481 18573552))) (.lf 15946910 25098217))) (.spC (.spT (.spC (.spT (.lf 9763114 15296335) (.lf 11789420 18520005)) (.spT (.lf 9744027 15250778) (.lf 11766372 18468145))) (.lf 15900220 24973707)) (.spT (.spC (.spT (.lf 9725014 15207170) (.lf 11743413 18418260)) (.spT (.lf 9705964 15155951) (.lf 11720409 18360750))) (.lf 15869196 24865120)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) c4_B10_sub_49_p0 c4_B10_sub_49_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) c4_B10_sub_49_p2 c4_B10_sub_49_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) c4_B10_sub_49_p4 c4_B10_sub_49_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) c4_B10_sub_49_p6 c4_B10_sub_49_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) c4_B10_sub_49_p8 c4_B10_sub_49_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) c4_B10_sub_49_p10 c4_B10_sub_49_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) c4_B10_sub_49_p12 c4_B10_sub_49_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) c4_B10_sub_49_p14 c4_B10_sub_49_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11461436 19250479) (.lf 13583924 22752585)) (.spT (.lf 11433427 19166088) (.lf 13550728 22659635))) (.lf 17759612 29735730)) (.spT (.spC (.spT (.lf 11394486 19080129) (.lf 13504576 22561777)) (.spT (.lf 11361039 18997852) (.lf 13464935 22469280))) (.lf 17673148 29510925))) (.spC (.spT (.spC (.spT (.lf 11338849 18910971) (.lf 13438635 22375619)) (.spT (.lf 11294470 18832485) (.lf 13386038 22283573))) (.lf 17586853 29303984)) (.spT (.spC (.spT (.lf 11255930 18750791) (.lf 13340362 22190103)) (.spT (.lf 11234074 18666807) (.lf 13314458 22099440))) (.lf 17501230 29098490)))) (.spC (.spC (.spT (.spC (.spT (.lf 11201178 18583488) (.lf 13275470 22006070)) (.spT (.lf 11168553 18516124) (.lf 13236804 21928737))) (.lf 17416099 28893742)) (.spT (.spC (.spT (.lf 11146644 18438879) (.lf 13210838 21844798)) (.spT (.lf 11103357 18362324) (.lf 13159534 21755016))) (.lf 17331308 28673285))) (.spC (.spT (.spC (.spT (.lf 11070848 18281411) (.lf 13121005 21664170)) (.spT (.lf 11043899 18206601) (.lf 13089065 21581125))) (.lf 17263739 28504362)) (.spT (.spC (.spT (.lf 10914940 18037449) (.lf 13057125 21505748)) (.spT (.lf 10933881 18009362) (.lf 13018946 21416665))) (.lf 17196434 28319274))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10902412 17939356) (.lf 12981477 21336852)) (.spT (.lf 10870472 17822686) (.lf 12943446 21260789))) (.lf 17130197 28136811)) (.spT (.spC (.spT (.lf 10843984 17750300) (.lf 12911907 21180026)) (.spT (.lf 10817497 17726991) (.lf 12880368 21098025))) (.lf 17046716 27953154))) (.spC (.spT (.spC (.spT (.lf 10785815 17612259) (.lf 12842644 21023586)) (.spT (.lf 10714659 17543605) (.lf 12817537 20948263))) (.lf 16963561 27769951)) (.spT (.spC (.spT (.lf 10683330 17470756) (.lf 12780058 20865459)) (.spT (.lf 10651939 17405627) (.lf 12742507 20790355))) (.lf 16913960 27604614)))) (.spC (.spC (.spT (.spC (.spT (.lf 10628431 17339792) (.lf 12714385 20717051)) (.spT (.lf 10607713 17278219) (.lf 12689601 20648894))) (.lf 16831802 27439652)) (.spT (.spC (.spT (.lf 10581861 17216372) (.lf 12658674 20578833)) (.spT (.lf 10556039 17150442) (.lf 12627785 20504697))) (.lf 16782586 27275600))) (.spC (.spT (.spC (.spT (.lf 10525113 17090536) (.lf 12590789 20434965)) (.spT (.lf 10504536 17023229) (.lf 12566174 20361118))) (.lf 16717061 27111739)) (.spT (.spC (.spT (.lf 10480754 16964927) (.lf 12537724 20295260)) (.spT (.lf 10460343 16910372) (.lf 12513308 20234220))) (.lf 16668133 26964955)))))) = true) ∧
    (evalC4Tree fn4_B10_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10436822 16839934) (.lf 12485170 20156308)) (.spT (.lf 10406334 16782759) (.lf 12448699 20089445))) (.lf 16598265 26798045)) (.spT (.spC (.spT (.lf 10386009 16724266) (.lf 12424385 20024493)) (.spT (.lf 10365764 16670151) (.lf 12400166 19963945))) (.lf 16533555 26652446))) (.spC (.spT (.spC (.spT (.lf 10340560 16613238) (.lf 12370016 19899023)) (.spT (.lf 10315327 16548811) (.lf 12339830 19826578))) (.lf 16485305 26507634)) (.spT (.spC (.spT (.lf 10247091 16452161) (.lf 12315753 19771641)) (.spT (.lf 10217041 16395682) (.lf 12279636 19705428))) (.lf 16437055 26378969)))) (.spC (.spC (.spT (.spC (.spT (.lf 10203597 16337554) (.lf 12263478 19642944)) (.spT (.lf 10178783 16285945) (.lf 12233654 19583297))) (.lf 16372956 26234810)) (.spT (.spC (.spT (.lf 10153939 16229171) (.lf 12203796 19518475)) (.spT (.lf 10134146 16176110) (.lf 12180007 19459002))) (.lf 16325035 26091048))) (.spC (.spT (.spC (.spT (.lf 10066851 16077642) (.lf 12156197 19401602)) (.spT (.lf 10047218 16024855) (.lf 12132489 19342332))) (.lf 16269291 25963586)) (.spT (.spC (.spT (.lf 10027613 15969034) (.lf 12108816 19280038)) (.spT (.lf 10008038 15922311) (.lf 12085177 19226852))) (.lf 16221696 25828735))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9988574 15869993) (.lf 12061675 19168107)) (.spT (.lf 9969065 15817540) (.lf 12038117 19109213))) (.lf 16166433 25694494)) (.spT (.spC (.spT (.lf 9950762 15774046) (.lf 12016015 19059675)) (.spT (.lf 9926563 15717748) (.lf 11986793 18995387))) (.lf 16127003 25576204))) (.spC (.spT (.spC (.spT (.lf 9907111 15673009) (.lf 11963304 18944225)) (.spT (.lf 9887818 15621136) (.lf 11940007 18885981))) (.lf 16071893 25450134)) (.spT (.spC (.spT (.lf 9868525 15577059) (.lf 11916709 18835534)) (.spT (.lf 9854083 15523698) (.lf 11899270 18777404))) (.lf 16040533 25340375)))) (.spC (.spC (.spT (.spC (.spT (.lf 9834897 15481920) (.lf 11876102 18729291)) (.spT (.lf 9815697 15430299) (.lf 11852917 18671331))) (.lf 15993675 25215130)) (.spT (.spC (.spT (.lf 9796568 15385069) (.lf 11829818 18619785)) (.spT (.lf 9782210 15343577) (.lf 11812481 18573552))) (.lf 15946910 25098217))) (.spC (.spT (.spC (.spT (.lf 9763114 15296335) (.lf 11789420 18520005)) (.spT (.lf 9744027 15250778) (.lf 11766372 18468145))) (.lf 15900220 24973707)) (.spT (.spC (.spT (.lf 9725014 15207170) (.lf 11743413 18418260)) (.spT (.lf 9705964 15155951) (.lf 11720409 18360750))) (.lf 15869196 24865120)))))) = true) :=
  ⟨c4_B10_sub_48, c4_B10_sub_49⟩
