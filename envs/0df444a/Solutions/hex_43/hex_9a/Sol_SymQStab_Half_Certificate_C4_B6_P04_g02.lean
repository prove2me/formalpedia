-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P04_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:28:40.726932+00:00
-- url     : https://prove2.me/submissions/bd265c9f-a1b8-48d1-b6c7-95f797e901ee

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_107_p0 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17088650 17809656) (.lf 19884974 20683656)) (.spT (.lf 17149610 17793092) (.lf 19865612 20664294))) (.lf 30929944 32144526)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p1 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17088650 17784872) (.lf 19884974 20658872)) (.spT (.lf 17149610 17768308) (.lf 19865612 20639510))) (.lf 30929944 32119743)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p2 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17111790 17751468) (.lf 19866749 20622834)) (.spT (.lf 17081328 17740360) (.lf 19876455 20613129))) (.lf 30830810 31983433)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p3 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17080306 17734066) (.lf 19875265 20606663)) (.spT (.lf 17080306 17714713) (.lf 19875265 20587310))) (.lf 30865299 31993041)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p4 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17082135 17698700) (.lf 19877393 20571604)) (.spT (.lf 17104206 17720846) (.lf 19857944 20552155))) (.lf 30815756 31906311)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p5 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17142991 17703138) (.lf 19857944 20534447)) (.spT (.lf 17120958 17700365) (.lf 19877393 20534447))) (.lf 30815756 31869153)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p6 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17104206 17685400) (.lf 19857944 20516709)) (.spT (.lf 17142991 17665951) (.lf 19857944 20497259))) (.lf 30815756 31831966)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p7 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17120958 17657856) (.lf 19877393 20491937)) (.spT (.lf 17142991 17641179) (.lf 19857944 20472488))) (.lf 30815756 31807194)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p8 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17112582 17631780) (.lf 19867669 20464474)) (.spT (.lf 17120958 17620668) (.lf 19877393 20454750))) (.lf 30815756 31770007)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p9 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17119145 17612889) (.lf 19875288 20446670)) (.spT (.lf 17110806 17594907) (.lf 19865607 20427308))) (.lf 30830803 31747993)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p10 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17119149 17588097) (.lf 19875293 20421879)) (.spT (.lf 17110810 17570115) (.lf 19865612 20402517))) (.lf 30830810 31723205)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p11 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17119149 17560603) (.lf 19875293 20394385)) (.spT (.lf 17127487 17549541) (.lf 19884974 20384704))) (.lf 30929944 31686029)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p12 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17127471 17544152) (.lf 19884955 20379312)) (.spT (.lf 17127471 17524790) (.lf 19884955 20359950))) (.lf 30929915 31661265)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p13 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17127491 17516615) (.lf 19884979 20351778)) (.spT (.lf 17119149 17508311) (.lf 19875293 20342093))) (.lf 30945017 31639240)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p14 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17135842 17497372) (.lf 19894674 20333918)) (.spT (.lf 17119157 17480763) (.lf 19875302 20314546))) (.lf 30945032 31602013)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_107_p15 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17135842 17511433) (.lf 19894674 20309122)) (.spT (.lf 17135842 17492062) (.lf 19894674 20289750))) (.lf 30945032 31577217)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_107 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17088650 17809656) (.lf 19884974 20683656)) (.spT (.lf 17149610 17793092) (.lf 19865612 20664294))) (.lf 30929944 32144526)) (.spT (.spC (.spT (.lf 17088650 17784872) (.lf 19884974 20658872)) (.spT (.lf 17149610 17768308) (.lf 19865612 20639510))) (.lf 30929944 32119743))) (.spC (.spT (.spC (.spT (.lf 17111790 17751468) (.lf 19866749 20622834)) (.spT (.lf 17081328 17740360) (.lf 19876455 20613129))) (.lf 30830810 31983433)) (.spT (.spC (.spT (.lf 17080306 17734066) (.lf 19875265 20606663)) (.spT (.lf 17080306 17714713) (.lf 19875265 20587310))) (.lf 30865299 31993041)))) (.spC (.spC (.spT (.spC (.spT (.lf 17082135 17698700) (.lf 19877393 20571604)) (.spT (.lf 17104206 17720846) (.lf 19857944 20552155))) (.lf 30815756 31906311)) (.spT (.spC (.spT (.lf 17142991 17703138) (.lf 19857944 20534447)) (.spT (.lf 17120958 17700365) (.lf 19877393 20534447))) (.lf 30815756 31869153))) (.spC (.spT (.spC (.spT (.lf 17104206 17685400) (.lf 19857944 20516709)) (.spT (.lf 17142991 17665951) (.lf 19857944 20497259))) (.lf 30815756 31831966)) (.spT (.spC (.spT (.lf 17120958 17657856) (.lf 19877393 20491937)) (.spT (.lf 17142991 17641179) (.lf 19857944 20472488))) (.lf 30815756 31807194))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17112582 17631780) (.lf 19867669 20464474)) (.spT (.lf 17120958 17620668) (.lf 19877393 20454750))) (.lf 30815756 31770007)) (.spT (.spC (.spT (.lf 17119145 17612889) (.lf 19875288 20446670)) (.spT (.lf 17110806 17594907) (.lf 19865607 20427308))) (.lf 30830803 31747993))) (.spC (.spT (.spC (.spT (.lf 17119149 17588097) (.lf 19875293 20421879)) (.spT (.lf 17110810 17570115) (.lf 19865612 20402517))) (.lf 30830810 31723205)) (.spT (.spC (.spT (.lf 17119149 17560603) (.lf 19875293 20394385)) (.spT (.lf 17127487 17549541) (.lf 19884974 20384704))) (.lf 30929944 31686029)))) (.spC (.spC (.spT (.spC (.spT (.lf 17127471 17544152) (.lf 19884955 20379312)) (.spT (.lf 17127471 17524790) (.lf 19884955 20359950))) (.lf 30929915 31661265)) (.spT (.spC (.spT (.lf 17127491 17516615) (.lf 19884979 20351778)) (.spT (.lf 17119149 17508311) (.lf 19875293 20342093))) (.lf 30945017 31639240))) (.spC (.spT (.spC (.spT (.lf 17135842 17497372) (.lf 19894674 20333918)) (.spT (.lf 17119157 17480763) (.lf 19875302 20314546))) (.lf 30945032 31602013)) (.spT (.spC (.spT (.lf 17135842 17511433) (.lf 19894674 20309122)) (.spT (.lf 17135842 17492062) (.lf 19894674 20289750))) (.lf 30945032 31577217)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B6_sub_107_p0 c4_B6_sub_107_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B6_sub_107_p2 c4_B6_sub_107_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B6_sub_107_p4 c4_B6_sub_107_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B6_sub_107_p6 c4_B6_sub_107_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B6_sub_107_p8 c4_B6_sub_107_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B6_sub_107_p10 c4_B6_sub_107_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B6_sub_107_p12 c4_B6_sub_107_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B6_sub_107_p14 c4_B6_sub_107_p15))))

private theorem c4_B6_sub_108_p0 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17136705 17485435) (.lf 19895676 20283265)) (.spT (.lf 17136705 17475720) (.lf 19895676 20273550))) (.lf 30910240 31506004)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p1 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17136701 17467605) (.lf 19895671 20265434)) (.spT (.lf 17136701 17457886) (.lf 19895671 20255715))) (.lf 30925332 31483934)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p2 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17145073 17451156) (.lf 19905391 20250352)) (.spT (.lf 17145073 17441437) (.lf 19905391 20240633))) (.lf 30925332 31459132)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p3 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17145069 17423603) (.lf 19905386 20222798)) (.spT (.lf 17153444 17422236) (.lf 19915110 20222798))) (.lf 30940433 31437051)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p4 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17153440 17407136) (.lf 19915105 20207698)) (.spT (.lf 17153440 17397412) (.lf 19915105 20197974))) (.lf 30940425 31412224)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p5 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17161816 17388978) (.lf 19924829 20190908)) (.spT (.lf 17161816 17379250) (.lf 19924829 20181179))) (.lf 30955533 31390133)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p6 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17170208 17389210) (.lf 19934573 20173042)) (.spT (.lf 17170208 17379477) (.lf 19934573 20163309))) (.lf 30970670 31318298)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p7 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17170204 17354592) (.lf 19934568 20157891)) (.spT (.lf 17178592 17362961) (.lf 19944306 20148152))) (.lf 30985793 31308588)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p8 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17178617 17335274) (.lf 19944335 20139947)) (.spT (.lf 17187009 17343648) (.lf 19954078 20130203))) (.lf 31000974 31286364)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p9 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17187009 17338254) (.lf 19954078 20124809)) (.spT (.lf 17195401 17327150) (.lf 19963821 20115066))) (.lf 31000974 31261484)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p10 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17195393 17319033) (.lf 19963812 20106948)) (.spT (.lf 17203793 17317671) (.lf 19973564 20106948))) (.lf 31031249 31254498)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p11 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17203789 17299805) (.lf 19973560 20089082)) (.spT (.lf 17212193 17298443) (.lf 19983317 20089082))) (.lf 31046401 31232318)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p12 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17212169 17302825) (.lf 19983289 20073945)) (.spT (.lf 17220577 17281946) (.lf 19993051 20073945))) (.lf 31061523 31172750)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p13 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17220573 17274882) (.lf 19993046 20066880)) (.spT (.lf 17228986 17283285) (.lf 20002813 20057113))) (.lf 31076690 31150524)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p14 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17237406 17276503) (.lf 20012590 20051686)) (.spT (.lf 17237406 17266731) (.lf 20012590 20041914))) (.lf 31091879 31140747)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_108_p15 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17245827 17259953) (.lf 20022366 20036492)) (.spT (.lf 17245827 17250177) (.lf 20022366 20026716))) (.lf 31107068 31130970)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_108 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17136705 17485435) (.lf 19895676 20283265)) (.spT (.lf 17136705 17475720) (.lf 19895676 20273550))) (.lf 30910240 31506004)) (.spT (.spC (.spT (.lf 17136701 17467605) (.lf 19895671 20265434)) (.spT (.lf 17136701 17457886) (.lf 19895671 20255715))) (.lf 30925332 31483934))) (.spC (.spT (.spC (.spT (.lf 17145073 17451156) (.lf 19905391 20250352)) (.spT (.lf 17145073 17441437) (.lf 19905391 20240633))) (.lf 30925332 31459132)) (.spT (.spC (.spT (.lf 17145069 17423603) (.lf 19905386 20222798)) (.spT (.lf 17153444 17422236) (.lf 19915110 20222798))) (.lf 30940433 31437051)))) (.spC (.spC (.spT (.spC (.spT (.lf 17153440 17407136) (.lf 19915105 20207698)) (.spT (.lf 17153440 17397412) (.lf 19915105 20197974))) (.lf 30940425 31412224)) (.spT (.spC (.spT (.lf 17161816 17388978) (.lf 19924829 20190908)) (.spT (.lf 17161816 17379250) (.lf 19924829 20181179))) (.lf 30955533 31390133))) (.spC (.spT (.spC (.spT (.lf 17170208 17389210) (.lf 19934573 20173042)) (.spT (.lf 17170208 17379477) (.lf 19934573 20163309))) (.lf 30970670 31318298)) (.spT (.spC (.spT (.lf 17170204 17354592) (.lf 19934568 20157891)) (.spT (.lf 17178592 17362961) (.lf 19944306 20148152))) (.lf 30985793 31308588))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17178617 17335274) (.lf 19944335 20139947)) (.spT (.lf 17187009 17343648) (.lf 19954078 20130203))) (.lf 31000974 31286364)) (.spT (.spC (.spT (.lf 17187009 17338254) (.lf 19954078 20124809)) (.spT (.lf 17195401 17327150) (.lf 19963821 20115066))) (.lf 31000974 31261484))) (.spC (.spT (.spC (.spT (.lf 17195393 17319033) (.lf 19963812 20106948)) (.spT (.lf 17203793 17317671) (.lf 19973564 20106948))) (.lf 31031249 31254498)) (.spT (.spC (.spT (.lf 17203789 17299805) (.lf 19973560 20089082)) (.spT (.lf 17212193 17298443) (.lf 19983317 20089082))) (.lf 31046401 31232318)))) (.spC (.spC (.spT (.spC (.spT (.lf 17212169 17302825) (.lf 19983289 20073945)) (.spT (.lf 17220577 17281946) (.lf 19993051 20073945))) (.lf 31061523 31172750)) (.spT (.spC (.spT (.lf 17220573 17274882) (.lf 19993046 20066880)) (.spT (.lf 17228986 17283285) (.lf 20002813 20057113))) (.lf 31076690 31150524))) (.spC (.spT (.spC (.spT (.lf 17237406 17276503) (.lf 20012590 20051686)) (.spT (.lf 17237406 17266731) (.lf 20012590 20041914))) (.lf 31091879 31140747)) (.spT (.spC (.spT (.lf 17245827 17259953) (.lf 20022366 20036492)) (.spT (.lf 17245827 17250177) (.lf 20022366 20026716))) (.lf 31107068 31130970)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) c4_B6_sub_108_p0 c4_B6_sub_108_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) c4_B6_sub_108_p2 c4_B6_sub_108_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) c4_B6_sub_108_p4 c4_B6_sub_108_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) c4_B6_sub_108_p6 c4_B6_sub_108_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B6_sub_108_p8 c4_B6_sub_108_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B6_sub_108_p10 c4_B6_sub_108_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B6_sub_108_p12 c4_B6_sub_108_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B6_sub_108_p14 c4_B6_sub_108_p15))))

private theorem c4_B6_sub_109_p0 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47465703 47465703) (.lf 48194366 52254555)) (.spT (.lf 47389245 47389245) (.lf 48170845 52160471))) (.spC (.spT (.lf 47314281 47314281) (.lf 48100328 52019484)) (.spT (.lf 47240794 47240794) (.lf 48076853 51925584)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_109_p1 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 47168772 47168772) (.lf 48030006 51808426)) (.spT (.lf 47098198 47098198) (.lf 47983125 51691222))) (.spC (.spT (.lf 47029060 47029060) (.lf 47936277 51574076)) (.spT (.lf 46961344 46961344) (.lf 47912871 51480450)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_109_p2 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46895037 46895037) (.lf 47865784 51362776)) (.spT (.lf 46830125 46830125) (.lf 47842423 51269334))) (.spC (.spT (.lf 46766598 46766598) (.lf 47795702 51152508)) (.spT (.lf 46704441 46704441) (.lf 47772364 51059157)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_109_p3 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46643644 46643644) (.lf 47749129 50965920)) (.spT (.lf 46584195 46584195) (.lf 47725825 50872705))) (.spC (.spT (.lf 46526083 46526083) (.lf 47655948 50756221)) (.spT (.lf 46469297 46469297) (.lf 47655948 50663143)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_109_p4 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46413826 46413826) (.lf 47610190 50571598)) (.spT (.lf 46359661 46359661) (.lf 47586942 50478609))) (.spC (.spT (.lf 46306790 46306790) (.lf 47563718 50385666)) (.spT (.lf 46255204 46255204) (.lf 47563718 50315992)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_109_p5 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46204894 46204894) (.lf 47540482 50223026)) (.spT (.lf 46155850 46155850) (.lf 47517280 50130219))) (.spC (.spT (.lf 46108064 46108064) (.lf 47494078 50060591)) (.spT (.lf 46061527 46061527) (.lf 47470888 49967829)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_109_p6 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 46016230 46016230) (.lf 47470978 49898405)) (.spT (.lf 45972166 45972166) (.lf 47447811 49805733))) (.spC (.spT (.lf 45929326 45929326) (.lf 47424654 49736286)) (.spT (.lf 45887702 45887702) (.lf 47424654 49643660)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_109_p7 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 45847288 45847288) (.lf 47401475 49574088)) (.spT (.lf 45808076 45808076) (.lf 47401475 49504653))) (.spC (.spT (.lf 45770059 45770059) (.lf 47378341 49435273)) (.spT (.lf 45733231 45733231) (.lf 47378341 49365871)))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_109 :
    evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 47465703 47465703) (.lf 48194366 52254555)) (.spT (.lf 47389245 47389245) (.lf 48170845 52160471))) (.spC (.spT (.lf 47314281 47314281) (.lf 48100328 52019484)) (.spT (.lf 47240794 47240794) (.lf 48076853 51925584)))) (.spC (.spC (.spT (.lf 47168772 47168772) (.lf 48030006 51808426)) (.spT (.lf 47098198 47098198) (.lf 47983125 51691222))) (.spC (.spT (.lf 47029060 47029060) (.lf 47936277 51574076)) (.spT (.lf 46961344 46961344) (.lf 47912871 51480450))))) (.spC (.spC (.spC (.spT (.lf 46895037 46895037) (.lf 47865784 51362776)) (.spT (.lf 46830125 46830125) (.lf 47842423 51269334))) (.spC (.spT (.lf 46766598 46766598) (.lf 47795702 51152508)) (.spT (.lf 46704441 46704441) (.lf 47772364 51059157)))) (.spC (.spC (.spT (.lf 46643644 46643644) (.lf 47749129 50965920)) (.spT (.lf 46584195 46584195) (.lf 47725825 50872705))) (.spC (.spT (.lf 46526083 46526083) (.lf 47655948 50756221)) (.spT (.lf 46469297 46469297) (.lf 47655948 50663143)))))) (.spC (.spC (.spC (.spC (.spT (.lf 46413826 46413826) (.lf 47610190 50571598)) (.spT (.lf 46359661 46359661) (.lf 47586942 50478609))) (.spC (.spT (.lf 46306790 46306790) (.lf 47563718 50385666)) (.spT (.lf 46255204 46255204) (.lf 47563718 50315992)))) (.spC (.spC (.spT (.lf 46204894 46204894) (.lf 47540482 50223026)) (.spT (.lf 46155850 46155850) (.lf 47517280 50130219))) (.spC (.spT (.lf 46108064 46108064) (.lf 47494078 50060591)) (.spT (.lf 46061527 46061527) (.lf 47470888 49967829))))) (.spC (.spC (.spC (.spT (.lf 46016230 46016230) (.lf 47470978 49898405)) (.spT (.lf 45972166 45972166) (.lf 47447811 49805733))) (.spC (.spT (.lf 45929326 45929326) (.lf 47424654 49736286)) (.spT (.lf 45887702 45887702) (.lf 47424654 49643660)))) (.spC (.spC (.spT (.lf 45847288 45847288) (.lf 47401475 49574088)) (.spT (.lf 45808076 45808076) (.lf 47401475 49504653))) (.spC (.spT (.lf 45770059 45770059) (.lf 47378341 49435273)) (.spT (.lf 45733231 45733231) (.lf 47378341 49365871))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B6_sub_109_p0 c4_B6_sub_109_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B6_sub_109_p2 c4_B6_sub_109_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B6_sub_109_p4 c4_B6_sub_109_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B6_sub_109_p6 c4_B6_sub_109_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17088650 17809656) (.lf 19884974 20683656)) (.spT (.lf 17149610 17793092) (.lf 19865612 20664294))) (.lf 30929944 32144526)) (.spT (.spC (.spT (.lf 17088650 17784872) (.lf 19884974 20658872)) (.spT (.lf 17149610 17768308) (.lf 19865612 20639510))) (.lf 30929944 32119743))) (.spC (.spT (.spC (.spT (.lf 17111790 17751468) (.lf 19866749 20622834)) (.spT (.lf 17081328 17740360) (.lf 19876455 20613129))) (.lf 30830810 31983433)) (.spT (.spC (.spT (.lf 17080306 17734066) (.lf 19875265 20606663)) (.spT (.lf 17080306 17714713) (.lf 19875265 20587310))) (.lf 30865299 31993041)))) (.spC (.spC (.spT (.spC (.spT (.lf 17082135 17698700) (.lf 19877393 20571604)) (.spT (.lf 17104206 17720846) (.lf 19857944 20552155))) (.lf 30815756 31906311)) (.spT (.spC (.spT (.lf 17142991 17703138) (.lf 19857944 20534447)) (.spT (.lf 17120958 17700365) (.lf 19877393 20534447))) (.lf 30815756 31869153))) (.spC (.spT (.spC (.spT (.lf 17104206 17685400) (.lf 19857944 20516709)) (.spT (.lf 17142991 17665951) (.lf 19857944 20497259))) (.lf 30815756 31831966)) (.spT (.spC (.spT (.lf 17120958 17657856) (.lf 19877393 20491937)) (.spT (.lf 17142991 17641179) (.lf 19857944 20472488))) (.lf 30815756 31807194))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17112582 17631780) (.lf 19867669 20464474)) (.spT (.lf 17120958 17620668) (.lf 19877393 20454750))) (.lf 30815756 31770007)) (.spT (.spC (.spT (.lf 17119145 17612889) (.lf 19875288 20446670)) (.spT (.lf 17110806 17594907) (.lf 19865607 20427308))) (.lf 30830803 31747993))) (.spC (.spT (.spC (.spT (.lf 17119149 17588097) (.lf 19875293 20421879)) (.spT (.lf 17110810 17570115) (.lf 19865612 20402517))) (.lf 30830810 31723205)) (.spT (.spC (.spT (.lf 17119149 17560603) (.lf 19875293 20394385)) (.spT (.lf 17127487 17549541) (.lf 19884974 20384704))) (.lf 30929944 31686029)))) (.spC (.spC (.spT (.spC (.spT (.lf 17127471 17544152) (.lf 19884955 20379312)) (.spT (.lf 17127471 17524790) (.lf 19884955 20359950))) (.lf 30929915 31661265)) (.spT (.spC (.spT (.lf 17127491 17516615) (.lf 19884979 20351778)) (.spT (.lf 17119149 17508311) (.lf 19875293 20342093))) (.lf 30945017 31639240))) (.spC (.spT (.spC (.spT (.lf 17135842 17497372) (.lf 19894674 20333918)) (.spT (.lf 17119157 17480763) (.lf 19875302 20314546))) (.lf 30945032 31602013)) (.spT (.spC (.spT (.lf 17135842 17511433) (.lf 19894674 20309122)) (.spT (.lf 17135842 17492062) (.lf 19894674 20289750))) (.lf 30945032 31577217)))))) = true) ∧
    (evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17136705 17485435) (.lf 19895676 20283265)) (.spT (.lf 17136705 17475720) (.lf 19895676 20273550))) (.lf 30910240 31506004)) (.spT (.spC (.spT (.lf 17136701 17467605) (.lf 19895671 20265434)) (.spT (.lf 17136701 17457886) (.lf 19895671 20255715))) (.lf 30925332 31483934))) (.spC (.spT (.spC (.spT (.lf 17145073 17451156) (.lf 19905391 20250352)) (.spT (.lf 17145073 17441437) (.lf 19905391 20240633))) (.lf 30925332 31459132)) (.spT (.spC (.spT (.lf 17145069 17423603) (.lf 19905386 20222798)) (.spT (.lf 17153444 17422236) (.lf 19915110 20222798))) (.lf 30940433 31437051)))) (.spC (.spC (.spT (.spC (.spT (.lf 17153440 17407136) (.lf 19915105 20207698)) (.spT (.lf 17153440 17397412) (.lf 19915105 20197974))) (.lf 30940425 31412224)) (.spT (.spC (.spT (.lf 17161816 17388978) (.lf 19924829 20190908)) (.spT (.lf 17161816 17379250) (.lf 19924829 20181179))) (.lf 30955533 31390133))) (.spC (.spT (.spC (.spT (.lf 17170208 17389210) (.lf 19934573 20173042)) (.spT (.lf 17170208 17379477) (.lf 19934573 20163309))) (.lf 30970670 31318298)) (.spT (.spC (.spT (.lf 17170204 17354592) (.lf 19934568 20157891)) (.spT (.lf 17178592 17362961) (.lf 19944306 20148152))) (.lf 30985793 31308588))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17178617 17335274) (.lf 19944335 20139947)) (.spT (.lf 17187009 17343648) (.lf 19954078 20130203))) (.lf 31000974 31286364)) (.spT (.spC (.spT (.lf 17187009 17338254) (.lf 19954078 20124809)) (.spT (.lf 17195401 17327150) (.lf 19963821 20115066))) (.lf 31000974 31261484))) (.spC (.spT (.spC (.spT (.lf 17195393 17319033) (.lf 19963812 20106948)) (.spT (.lf 17203793 17317671) (.lf 19973564 20106948))) (.lf 31031249 31254498)) (.spT (.spC (.spT (.lf 17203789 17299805) (.lf 19973560 20089082)) (.spT (.lf 17212193 17298443) (.lf 19983317 20089082))) (.lf 31046401 31232318)))) (.spC (.spC (.spT (.spC (.spT (.lf 17212169 17302825) (.lf 19983289 20073945)) (.spT (.lf 17220577 17281946) (.lf 19993051 20073945))) (.lf 31061523 31172750)) (.spT (.spC (.spT (.lf 17220573 17274882) (.lf 19993046 20066880)) (.spT (.lf 17228986 17283285) (.lf 20002813 20057113))) (.lf 31076690 31150524))) (.spC (.spT (.spC (.spT (.lf 17237406 17276503) (.lf 20012590 20051686)) (.spT (.lf 17237406 17266731) (.lf 20012590 20041914))) (.lf 31091879 31140747)) (.spT (.spC (.spT (.lf 17245827 17259953) (.lf 20022366 20036492)) (.spT (.lf 17245827 17250177) (.lf 20022366 20026716))) (.lf 31107068 31130970)))))) = true) ∧
    (evalC4Tree fn4_B6_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 47465703 47465703) (.lf 48194366 52254555)) (.spT (.lf 47389245 47389245) (.lf 48170845 52160471))) (.spC (.spT (.lf 47314281 47314281) (.lf 48100328 52019484)) (.spT (.lf 47240794 47240794) (.lf 48076853 51925584)))) (.spC (.spC (.spT (.lf 47168772 47168772) (.lf 48030006 51808426)) (.spT (.lf 47098198 47098198) (.lf 47983125 51691222))) (.spC (.spT (.lf 47029060 47029060) (.lf 47936277 51574076)) (.spT (.lf 46961344 46961344) (.lf 47912871 51480450))))) (.spC (.spC (.spC (.spT (.lf 46895037 46895037) (.lf 47865784 51362776)) (.spT (.lf 46830125 46830125) (.lf 47842423 51269334))) (.spC (.spT (.lf 46766598 46766598) (.lf 47795702 51152508)) (.spT (.lf 46704441 46704441) (.lf 47772364 51059157)))) (.spC (.spC (.spT (.lf 46643644 46643644) (.lf 47749129 50965920)) (.spT (.lf 46584195 46584195) (.lf 47725825 50872705))) (.spC (.spT (.lf 46526083 46526083) (.lf 47655948 50756221)) (.spT (.lf 46469297 46469297) (.lf 47655948 50663143)))))) (.spC (.spC (.spC (.spC (.spT (.lf 46413826 46413826) (.lf 47610190 50571598)) (.spT (.lf 46359661 46359661) (.lf 47586942 50478609))) (.spC (.spT (.lf 46306790 46306790) (.lf 47563718 50385666)) (.spT (.lf 46255204 46255204) (.lf 47563718 50315992)))) (.spC (.spC (.spT (.lf 46204894 46204894) (.lf 47540482 50223026)) (.spT (.lf 46155850 46155850) (.lf 47517280 50130219))) (.spC (.spT (.lf 46108064 46108064) (.lf 47494078 50060591)) (.spT (.lf 46061527 46061527) (.lf 47470888 49967829))))) (.spC (.spC (.spC (.spT (.lf 46016230 46016230) (.lf 47470978 49898405)) (.spT (.lf 45972166 45972166) (.lf 47447811 49805733))) (.spC (.spT (.lf 45929326 45929326) (.lf 47424654 49736286)) (.spT (.lf 45887702 45887702) (.lf 47424654 49643660)))) (.spC (.spC (.spT (.lf 45847288 45847288) (.lf 47401475 49574088)) (.spT (.lf 45808076 45808076) (.lf 47401475 49504653))) (.spC (.spT (.lf 45770059 45770059) (.lf 47378341 49435273)) (.spT (.lf 45733231 45733231) (.lf 47378341 49365871))))))) = true) :=
  ⟨c4_B6_sub_107, c4_B6_sub_108, c4_B6_sub_109⟩
