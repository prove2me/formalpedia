-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:50.799904+00:00
-- url     : https://prove2.me/submissions/b189da6d-0d39-4523-820b-251e2efe6037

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_23_p0 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12490371 28614357) (.lf 15522015 35526505)) (.spT (.lf 12417470 28352716) (.lf 15431419 35224520))) (.spC (.spT (.lf 12320269 27984319) (.lf 15310625 34921946)) (.spT (.lf 12248220 27741360) (.lf 15221089 34638416)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_23_p1 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12059508 27501329) (.lf 15133500 34358696)) (.spT (.lf 12000738 27033938) (.lf 15059750 34093196))) (.spC (.spT (.lf 11918780 26817737) (.lf 14956901 33828784)) (.spT (.lf 11860809 26589946) (.lf 14884153 33566893)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_23_p2 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11804382 26380593) (.lf 14813342 33324347)) (.spT (.lf 11735418 26175954) (.lf 14726799 33079141))) (.spC (.spT (.lf 11563701 25865350) (.lf 14654988 32849368)) (.spT (.lf 11393468 25549967) (.lf 14583639 32613918)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_23_p3 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11338047 25364068) (.lf 14512700 32393657)) (.spT (.lf 11282847 25186325) (.lf 14442044 32181690))) (.spC (.spT (.lf 11227840 25009121) (.lf 14371636 31970382)) (.spT (.lf 11184067 24714308) (.lf 14315606 31760271)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_23_p4 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11135009 24542833) (.lf 14252811 31557889)) (.spT (.lf 11080745 24382537) (.lf 14183353 31363406))) (.spC (.spT (.lf 10927148 24119408) (.lf 14128030 31183423)) (.spT (.lf 10884547 23954168) (.lf 14072950 30990643)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_23_p5 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10842294 23803902) (.lf 14018320 30813062)) (.spT (.lf 10800024 23653608) (.lf 13963668 30635442))) (.spC (.spT (.lf 10659764 23402335) (.lf 13922957 30472587)) (.spT (.lf 10607816 23260379) (.lf 13855107 30296175)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_23_p6 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10566372 23125548) (.lf 13800976 30133856)) (.spT (.lf 10535446 22890448) (.lf 13760583 29985748))) (.spC (.spT (.lf 10494492 22757504) (.lf 13707092 29825223)) (.spT (.lf 10463777 22631089) (.lf 13666973 29678122)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_23_p7 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10316624 22392354) (.lf 13613689 29518270)) (.spT (.lf 10286458 22267235) (.lf 13573883 29372314))) (.spC (.spT (.lf 10256293 22142322) (.lf 13534077 29226565)) (.spT (.lf 10226304 22031125) (.lf 13494504 29094654)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_23 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 12490371 28614357) (.lf 15522015 35526505)) (.spT (.lf 12417470 28352716) (.lf 15431419 35224520))) (.spC (.spT (.lf 12320269 27984319) (.lf 15310625 34921946)) (.spT (.lf 12248220 27741360) (.lf 15221089 34638416)))) (.spC (.spC (.spT (.lf 12059508 27501329) (.lf 15133500 34358696)) (.spT (.lf 12000738 27033938) (.lf 15059750 34093196))) (.spC (.spT (.lf 11918780 26817737) (.lf 14956901 33828784)) (.spT (.lf 11860809 26589946) (.lf 14884153 33566893))))) (.spC (.spC (.spC (.spT (.lf 11804382 26380593) (.lf 14813342 33324347)) (.spT (.lf 11735418 26175954) (.lf 14726799 33079141))) (.spC (.spT (.lf 11563701 25865350) (.lf 14654988 32849368)) (.spT (.lf 11393468 25549967) (.lf 14583639 32613918)))) (.spC (.spC (.spT (.lf 11338047 25364068) (.lf 14512700 32393657)) (.spT (.lf 11282847 25186325) (.lf 14442044 32181690))) (.spC (.spT (.lf 11227840 25009121) (.lf 14371636 31970382)) (.spT (.lf 11184067 24714308) (.lf 14315606 31760271)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11135009 24542833) (.lf 14252811 31557889)) (.spT (.lf 11080745 24382537) (.lf 14183353 31363406))) (.spC (.spT (.lf 10927148 24119408) (.lf 14128030 31183423)) (.spT (.lf 10884547 23954168) (.lf 14072950 30990643)))) (.spC (.spC (.spT (.lf 10842294 23803902) (.lf 14018320 30813062)) (.spT (.lf 10800024 23653608) (.lf 13963668 30635442))) (.spC (.spT (.lf 10659764 23402335) (.lf 13922957 30472587)) (.spT (.lf 10607816 23260379) (.lf 13855107 30296175))))) (.spC (.spC (.spC (.spT (.lf 10566372 23125548) (.lf 13800976 30133856)) (.spT (.lf 10535446 22890448) (.lf 13760583 29985748))) (.spC (.spT (.lf 10494492 22757504) (.lf 13707092 29825223)) (.spT (.lf 10463777 22631089) (.lf 13666973 29678122)))) (.spC (.spC (.spT (.lf 10316624 22392354) (.lf 13613689 29518270)) (.spT (.lf 10286458 22267235) (.lf 13573883 29372314))) (.spC (.spT (.lf 10256293 22142322) (.lf 13534077 29226565)) (.spT (.lf 10226304 22031125) (.lf 13494504 29094654))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B13_sub_23_p0 c4_B13_sub_23_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B13_sub_23_p2 c4_B13_sub_23_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B13_sub_23_p4 c4_B13_sub_23_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B13_sub_23_p6 c4_B13_sub_23_p7)))

private theorem c4_B13_sub_24_p0 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10188904 21922795) (.lf 13445151 28960492)) (.spT (.lf 10159083 21799104) (.lf 13405800 28816202))) (.spC (.spT (.lf 10025008 21597738) (.lf 13366678 28698785)) (.spT (.lf 9995667 21501155) (.lf 13327556 28581419)))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_24_p1 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 9966723 21380131) (.lf 13288964 28439893)) (.spT (.lf 9937552 21167629) (.lf 13250070 28310245))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_24_p2 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 9918105 21065100) (.lf 9918105 21065100)) (.lf 13224140 28193738)) (.spT (.spC (.lf 9889105 20976387) (.spT (.lf 8187868 17401214) (.lf 9840818 20937758))) (.lf 13185473 28084181))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_24_p3 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8125121 17284185) (.lf 9811467 20886833)) (.spT (.lf 8117140 17258546) (.lf 9801829 20819367))) (.lf 13159060 27986814)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_24_p4 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8101363 17206217) (.lf 9782778 20760117)) (.spT (.lf 8085447 17155541) (.lf 9763559 20702459))) (.lf 13120583 27858558)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_24_p5 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8069678 17074434) (.lf 9744517 20652499)) (.spT (.lf 8053793 17023931) (.lf 9725335 20594953))) (.lf 13094994 27756278)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_24_p6 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8030244 16978696) (.lf 9696898 20539276)) (.spT (.lf 8014405 16928341) (.lf 9677772 20481898))) (.lf 13056705 27641409)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_24_p7 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7998570 16845243) (.lf 9658650 20429508)) (.spT (.lf 7953142 16792663) (.lf 9649309 20373461))) (.lf 13025007 27533876)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_24_p8 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7933734 16738764) (.lf 9625763 20310824)) (.spT (.lf 7926054 16695630) (.lf 9616445 20264233))) (.lf 12993224 27425812)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_24_p9 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7901812 16650048) (.lf 9587032 20207736)) (.spT (.lf 7886318 16600630) (.lf 9568234 20151341))) (.lf 12967920 27337163)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_24_p10 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7870930 16522659) (.lf 9549564 20103746)) (.spT (.lf 7822084 16476342) (.lf 9535493 20052152))) (.lf 12942617 27235950)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_24 :
    evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10188904 21922795) (.lf 13445151 28960492)) (.spT (.lf 10159083 21799104) (.lf 13405800 28816202))) (.spC (.spT (.lf 10025008 21597738) (.lf 13366678 28698785)) (.spT (.lf 9995667 21501155) (.lf 13327556 28581419)))) (.spC (.spC (.spT (.lf 9966723 21380131) (.lf 13288964 28439893)) (.spT (.lf 9937552 21167629) (.lf 13250070 28310245))) (.spC (.spT (.spC (.lf 9918105 21065100) (.lf 9918105 21065100)) (.lf 13224140 28193738)) (.spT (.spC (.lf 9889105 20976387) (.spT (.lf 8187868 17401214) (.lf 9840818 20937758))) (.lf 13185473 28084181))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8125121 17284185) (.lf 9811467 20886833)) (.spT (.lf 8117140 17258546) (.lf 9801829 20819367))) (.lf 13159060 27986814)) (.spT (.spC (.spT (.lf 8101363 17206217) (.lf 9782778 20760117)) (.spT (.lf 8085447 17155541) (.lf 9763559 20702459))) (.lf 13120583 27858558))) (.spC (.spT (.spC (.spT (.lf 8069678 17074434) (.lf 9744517 20652499)) (.spT (.lf 8053793 17023931) (.lf 9725335 20594953))) (.lf 13094994 27756278)) (.spT (.spC (.spT (.lf 8030244 16978696) (.lf 9696898 20539276)) (.spT (.lf 8014405 16928341) (.lf 9677772 20481898))) (.lf 13056705 27641409)))) (.spC (.spC (.spT (.spC (.spT (.lf 7998570 16845243) (.lf 9658650 20429508)) (.spT (.lf 7953142 16792663) (.lf 9649309 20373461))) (.lf 13025007 27533876)) (.spT (.spC (.spT (.lf 7933734 16738764) (.lf 9625763 20310824)) (.spT (.lf 7926054 16695630) (.lf 9616445 20264233))) (.lf 12993224 27425812))) (.spC (.spT (.spC (.spT (.lf 7901812 16650048) (.lf 9587032 20207736)) (.spT (.lf 7886318 16600630) (.lf 9568234 20151341))) (.lf 12967920 27337163)) (.spT (.spC (.spT (.lf 7870930 16522659) (.lf 9549564 20103746)) (.spT (.lf 7822084 16476342) (.lf 9535493 20052152))) (.lf 12942617 27235950)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B13_sub_24_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) c4_B13_sub_24_p1 c4_B13_sub_24_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) c4_B13_sub_24_p3 c4_B13_sub_24_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) c4_B13_sub_24_p5 c4_B13_sub_24_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) c4_B13_sub_24_p7 c4_B13_sub_24_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) c4_B13_sub_24_p9 c4_B13_sub_24_p10))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 12490371 28614357) (.lf 15522015 35526505)) (.spT (.lf 12417470 28352716) (.lf 15431419 35224520))) (.spC (.spT (.lf 12320269 27984319) (.lf 15310625 34921946)) (.spT (.lf 12248220 27741360) (.lf 15221089 34638416)))) (.spC (.spC (.spT (.lf 12059508 27501329) (.lf 15133500 34358696)) (.spT (.lf 12000738 27033938) (.lf 15059750 34093196))) (.spC (.spT (.lf 11918780 26817737) (.lf 14956901 33828784)) (.spT (.lf 11860809 26589946) (.lf 14884153 33566893))))) (.spC (.spC (.spC (.spT (.lf 11804382 26380593) (.lf 14813342 33324347)) (.spT (.lf 11735418 26175954) (.lf 14726799 33079141))) (.spC (.spT (.lf 11563701 25865350) (.lf 14654988 32849368)) (.spT (.lf 11393468 25549967) (.lf 14583639 32613918)))) (.spC (.spC (.spT (.lf 11338047 25364068) (.lf 14512700 32393657)) (.spT (.lf 11282847 25186325) (.lf 14442044 32181690))) (.spC (.spT (.lf 11227840 25009121) (.lf 14371636 31970382)) (.spT (.lf 11184067 24714308) (.lf 14315606 31760271)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11135009 24542833) (.lf 14252811 31557889)) (.spT (.lf 11080745 24382537) (.lf 14183353 31363406))) (.spC (.spT (.lf 10927148 24119408) (.lf 14128030 31183423)) (.spT (.lf 10884547 23954168) (.lf 14072950 30990643)))) (.spC (.spC (.spT (.lf 10842294 23803902) (.lf 14018320 30813062)) (.spT (.lf 10800024 23653608) (.lf 13963668 30635442))) (.spC (.spT (.lf 10659764 23402335) (.lf 13922957 30472587)) (.spT (.lf 10607816 23260379) (.lf 13855107 30296175))))) (.spC (.spC (.spC (.spT (.lf 10566372 23125548) (.lf 13800976 30133856)) (.spT (.lf 10535446 22890448) (.lf 13760583 29985748))) (.spC (.spT (.lf 10494492 22757504) (.lf 13707092 29825223)) (.spT (.lf 10463777 22631089) (.lf 13666973 29678122)))) (.spC (.spC (.spT (.lf 10316624 22392354) (.lf 13613689 29518270)) (.spT (.lf 10286458 22267235) (.lf 13573883 29372314))) (.spC (.spT (.lf 10256293 22142322) (.lf 13534077 29226565)) (.spT (.lf 10226304 22031125) (.lf 13494504 29094654))))))) = true) ∧
    (evalC4Tree fn4_B13_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10188904 21922795) (.lf 13445151 28960492)) (.spT (.lf 10159083 21799104) (.lf 13405800 28816202))) (.spC (.spT (.lf 10025008 21597738) (.lf 13366678 28698785)) (.spT (.lf 9995667 21501155) (.lf 13327556 28581419)))) (.spC (.spC (.spT (.lf 9966723 21380131) (.lf 13288964 28439893)) (.spT (.lf 9937552 21167629) (.lf 13250070 28310245))) (.spC (.spT (.spC (.lf 9918105 21065100) (.lf 9918105 21065100)) (.lf 13224140 28193738)) (.spT (.spC (.lf 9889105 20976387) (.spT (.lf 8187868 17401214) (.lf 9840818 20937758))) (.lf 13185473 28084181))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8125121 17284185) (.lf 9811467 20886833)) (.spT (.lf 8117140 17258546) (.lf 9801829 20819367))) (.lf 13159060 27986814)) (.spT (.spC (.spT (.lf 8101363 17206217) (.lf 9782778 20760117)) (.spT (.lf 8085447 17155541) (.lf 9763559 20702459))) (.lf 13120583 27858558))) (.spC (.spT (.spC (.spT (.lf 8069678 17074434) (.lf 9744517 20652499)) (.spT (.lf 8053793 17023931) (.lf 9725335 20594953))) (.lf 13094994 27756278)) (.spT (.spC (.spT (.lf 8030244 16978696) (.lf 9696898 20539276)) (.spT (.lf 8014405 16928341) (.lf 9677772 20481898))) (.lf 13056705 27641409)))) (.spC (.spC (.spT (.spC (.spT (.lf 7998570 16845243) (.lf 9658650 20429508)) (.spT (.lf 7953142 16792663) (.lf 9649309 20373461))) (.lf 13025007 27533876)) (.spT (.spC (.spT (.lf 7933734 16738764) (.lf 9625763 20310824)) (.spT (.lf 7926054 16695630) (.lf 9616445 20264233))) (.lf 12993224 27425812))) (.spC (.spT (.spC (.spT (.lf 7901812 16650048) (.lf 9587032 20207736)) (.spT (.lf 7886318 16600630) (.lf 9568234 20151341))) (.lf 12967920 27337163)) (.spT (.spC (.spT (.lf 7870930 16522659) (.lf 9549564 20103746)) (.spT (.lf 7822084 16476342) (.lf 9535493 20052152))) (.lf 12942617 27235950)))))) = true) :=
  ⟨c4_B13_sub_23, c4_B13_sub_24⟩
