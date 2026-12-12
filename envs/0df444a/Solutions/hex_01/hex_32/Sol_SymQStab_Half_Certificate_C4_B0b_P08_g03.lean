-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P08_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:13:08.207532+00:00
-- url     : https://prove2.me/submissions/de50fbb3-5e82-4d2e-9cba-5ac03b7dd11d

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

private theorem c4_B0b_sub_135_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12377070 12377070) (.lf 14878978 14878978)) (.spT (.lf 12367464 12367464) (.lf 14869741 14869741))) (.spC (.spT (.lf 17380885 17380885) (.lf 18493149 18759991)) (.spT (.lf 17372018 17372018) (.lf 18484123 18750966)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_135_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12357886 12357886) (.lf 14860534 14860534)) (.spT (.lf 12348336 12348336) (.lf 14851356 14851356))) (.spC (.spT (.lf 17363182 17363182) (.lf 18479329 18739513)) (.spT (.lf 17354377 17354377) (.lf 18470301 18730486)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_135_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23631678 23631678) (.lf 28635862 28635862)) (.spT (.lf 23615860 23615860) (.lf 28621528 28621528))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_135_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12338813 12338813) (.lf 14842208 14842208)) (.spT (.lf 12329318 12329318) (.lf 14833089 14833089))) (.spC (.spT (.lf 17345602 17345602) (.lf 18461270 18728117)) (.spT (.lf 17336859 17336859) (.lf 18452251 18719098)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_135_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12319851 12319851) (.lf 14823999 14823999)) (.spT (.lf 12310411 12310411) (.lf 14814938 14814938))) (.spC (.spT (.lf 17328146 17328146) (.lf 18443276 18702299)) (.spT (.lf 17319464 17319464) (.lf 18434266 18702299)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_135_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23600182 23600182) (.lf 28607347 28607347)) (.spT (.lf 23584643 23584643) (.lf 28593317 28593317))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_135_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12300999 12300999) (.lf 14805905 14805905)) (.spT (.lf 12291613 12291613) (.lf 14796902 14796902))) (.spC (.spT (.lf 17310812 17310812) (.lf 18434306 18693390)) (.spT (.lf 17302191 17302191) (.lf 18425309 18684393)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_135_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12282255 12282255) (.lf 14787927 14787927)) (.spT (.lf 12272924 12272924) (.lf 14778981 14778981))) (.spC (.spT (.lf 17293600 17293600) (.lf 18416321 18675385)) (.spT (.lf 17285039 17285039) (.lf 18407329 18666393)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_135_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23569242 23569242) (.lf 28579437 28579437)) (.spT (.lf 23553977 23553977) (.lf 28565707 28565707))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_135_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12263620 12263620) (.lf 14770064 14770064)) (.spT (.lf 12254342 12254342) (.lf 14761174 14761174))) (.spC (.spT (.lf 17276508 17276508) (.lf 18398336 18657462)) (.spT (.lf 17268006 17268006) (.lf 18389357 18648482)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_135_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12245091 12245091) (.lf 14752313 14752313)) (.spT (.lf 12235867 12235867) (.lf 14743480 14743480))) (.spC (.spT (.lf 17259535 17259535) (.lf 18380378 18639464)) (.spT (.lf 17251093 17251093) (.lf 18371408 18630494)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_135_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23538848 23538848) (.lf 28552124 28552124)) (.spT (.lf 23523854 23523854) (.lf 28538688 28538688))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_135 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12377070 12377070) (.lf 14878978 14878978)) (.spT (.lf 12367464 12367464) (.lf 14869741 14869741))) (.spC (.spT (.lf 17380885 17380885) (.lf 18493149 18759991)) (.spT (.lf 17372018 17372018) (.lf 18484123 18750966)))) (.spT (.spC (.spT (.lf 12357886 12357886) (.lf 14860534 14860534)) (.spT (.lf 12348336 12348336) (.lf 14851356 14851356))) (.spC (.spT (.lf 17363182 17363182) (.lf 18479329 18739513)) (.spT (.lf 17354377 17354377) (.lf 18470301 18730486))))) (.spC (.spT (.lf 23631678 23631678) (.lf 28635862 28635862)) (.spT (.lf 23615860 23615860) (.lf 28621528 28621528)))) (.spT (.spC (.spT (.spC (.spT (.lf 12338813 12338813) (.lf 14842208 14842208)) (.spT (.lf 12329318 12329318) (.lf 14833089 14833089))) (.spC (.spT (.lf 17345602 17345602) (.lf 18461270 18728117)) (.spT (.lf 17336859 17336859) (.lf 18452251 18719098)))) (.spT (.spC (.spT (.lf 12319851 12319851) (.lf 14823999 14823999)) (.spT (.lf 12310411 12310411) (.lf 14814938 14814938))) (.spC (.spT (.lf 17328146 17328146) (.lf 18443276 18702299)) (.spT (.lf 17319464 17319464) (.lf 18434266 18702299))))) (.spC (.spT (.lf 23600182 23600182) (.lf 28607347 28607347)) (.spT (.lf 23584643 23584643) (.lf 28593317 28593317))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12300999 12300999) (.lf 14805905 14805905)) (.spT (.lf 12291613 12291613) (.lf 14796902 14796902))) (.spC (.spT (.lf 17310812 17310812) (.lf 18434306 18693390)) (.spT (.lf 17302191 17302191) (.lf 18425309 18684393)))) (.spT (.spC (.spT (.lf 12282255 12282255) (.lf 14787927 14787927)) (.spT (.lf 12272924 12272924) (.lf 14778981 14778981))) (.spC (.spT (.lf 17293600 17293600) (.lf 18416321 18675385)) (.spT (.lf 17285039 17285039) (.lf 18407329 18666393))))) (.spC (.spT (.lf 23569242 23569242) (.lf 28579437 28579437)) (.spT (.lf 23553977 23553977) (.lf 28565707 28565707)))) (.spT (.spC (.spT (.spC (.spT (.lf 12263620 12263620) (.lf 14770064 14770064)) (.spT (.lf 12254342 12254342) (.lf 14761174 14761174))) (.spC (.spT (.lf 17276508 17276508) (.lf 18398336 18657462)) (.spT (.lf 17268006 17268006) (.lf 18389357 18648482)))) (.spT (.spC (.spT (.lf 12245091 12245091) (.lf 14752313 14752313)) (.spT (.lf 12235867 12235867) (.lf 14743480 14743480))) (.spC (.spT (.lf 17259535 17259535) (.lf 18380378 18639464)) (.spT (.lf 17251093 17251093) (.lf 18371408 18630494))))) (.spC (.spT (.lf 23538848 23538848) (.lf 28552124 28552124)) (.spT (.lf 23523854 23523854) (.lf 28538688 28538688)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩) (by decide +kernel) c4_B0b_sub_135_p0 c4_B0b_sub_135_p1) c4_B0b_sub_135_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩) (by decide +kernel) c4_B0b_sub_135_p3 c4_B0b_sub_135_p4) c4_B0b_sub_135_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩) (by decide +kernel) c4_B0b_sub_135_p6 c4_B0b_sub_135_p7) c4_B0b_sub_135_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩) (by decide +kernel) c4_B0b_sub_135_p9 c4_B0b_sub_135_p10) c4_B0b_sub_135_p11)))

private theorem c4_B0b_sub_136_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12226669 12226669) (.lf 14734675 14734675)) (.spT (.lf 12217498 12217498) (.lf 14725898 14725898))) (.spC (.spT (.lf 17242681 17242681) (.lf 18362365 18621431)) (.spT (.lf 17234298 17234298) (.lf 18353403 18612470)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_136_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12208353 12208353) (.lf 14717149 14717149)) (.spT (.lf 12199234 12199234) (.lf 14708427 14708427))) (.spC (.spT (.lf 17225945 17225945) (.lf 18344433 18603460)) (.spT (.lf 17217621 17217621) (.lf 18335480 18594508)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_136_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23508993 23508993) (.lf 28525398 28525398)) (.spT (.lf 23494265 23494265) (.lf 28512253 28512253))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_136_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12190142 12190142) (.lf 14699733 14699733)) (.spT (.lf 12181075 12181075) (.lf 14691067 14691067))) (.spC (.spT (.lf 17209325 17209325) (.lf 18330606 18589710)) (.spT (.lf 17201059 17201059) (.lf 18321651 18580755)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_136_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12172034 12172034) (.lf 14682428 14682428)) (.spT (.lf 12163019 12163019) (.lf 14673816 14673816))) (.spC (.spT (.lf 17192822 17192822) (.lf 18312688 18571752)) (.spT (.lf 17184613 17184613) (.lf 18312688 18562806)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_136_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23479668 23479668) (.lf 28499252 28499252)) (.spT (.lf 23465203 23465203) (.lf 28486394 28486394))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_136_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12154030 12154030) (.lf 14665232 14665232)) (.spT (.lf 12145066 12145066) (.lf 14656674 14656674))) (.spC (.spT (.lf 17176434 17176434) (.lf 18303807 18554010)) (.spT (.lf 17168282 17168282) (.lf 18294865 18545068)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_136_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12136128 12136128) (.lf 14648144 14648144)) (.spT (.lf 12127215 12127215) (.lf 14639640 14639640))) (.spC (.spT (.lf 17160160 17160160) (.lf 18280950 18536028)) (.spT (.lf 17152065 17152065) (.lf 18280950 18536028)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_136_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23450867 23450867) (.lf 28473677 28473677)) (.spT (.lf 23436660 23436660) (.lf 28461101 28461101))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_136_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12118327 12118327) (.lf 14631163 14631163)) (.spT (.lf 12109465 12109465) (.lf 14622713 14622713))) (.spC (.spT (.lf 17143999 17143999) (.lf 18265802 18522483)) (.spT (.lf 17135961 17135961) (.lf 18265802 18513565)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_136_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12100628 12100628) (.lf 14614289 14614289)) (.spT (.lf 12091816 12091816) (.lf 14605892 14605892))) (.spC (.spT (.lf 17127951 17127951) (.lf 18251961 18504622)) (.spT (.lf 17119969 17119969) (.lf 18243036 18495697)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_136_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23422581 23422581) (.lf 28448664 28448664)) (.spT (.lf 23408629 23408629) (.lf 28436367 28436367))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_136 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12226669 12226669) (.lf 14734675 14734675)) (.spT (.lf 12217498 12217498) (.lf 14725898 14725898))) (.spC (.spT (.lf 17242681 17242681) (.lf 18362365 18621431)) (.spT (.lf 17234298 17234298) (.lf 18353403 18612470)))) (.spT (.spC (.spT (.lf 12208353 12208353) (.lf 14717149 14717149)) (.spT (.lf 12199234 12199234) (.lf 14708427 14708427))) (.spC (.spT (.lf 17225945 17225945) (.lf 18344433 18603460)) (.spT (.lf 17217621 17217621) (.lf 18335480 18594508))))) (.spC (.spT (.lf 23508993 23508993) (.lf 28525398 28525398)) (.spT (.lf 23494265 23494265) (.lf 28512253 28512253)))) (.spT (.spC (.spT (.spC (.spT (.lf 12190142 12190142) (.lf 14699733 14699733)) (.spT (.lf 12181075 12181075) (.lf 14691067 14691067))) (.spC (.spT (.lf 17209325 17209325) (.lf 18330606 18589710)) (.spT (.lf 17201059 17201059) (.lf 18321651 18580755)))) (.spT (.spC (.spT (.lf 12172034 12172034) (.lf 14682428 14682428)) (.spT (.lf 12163019 12163019) (.lf 14673816 14673816))) (.spC (.spT (.lf 17192822 17192822) (.lf 18312688 18571752)) (.spT (.lf 17184613 17184613) (.lf 18312688 18562806))))) (.spC (.spT (.lf 23479668 23479668) (.lf 28499252 28499252)) (.spT (.lf 23465203 23465203) (.lf 28486394 28486394))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12154030 12154030) (.lf 14665232 14665232)) (.spT (.lf 12145066 12145066) (.lf 14656674 14656674))) (.spC (.spT (.lf 17176434 17176434) (.lf 18303807 18554010)) (.spT (.lf 17168282 17168282) (.lf 18294865 18545068)))) (.spT (.spC (.spT (.lf 12136128 12136128) (.lf 14648144 14648144)) (.spT (.lf 12127215 12127215) (.lf 14639640 14639640))) (.spC (.spT (.lf 17160160 17160160) (.lf 18280950 18536028)) (.spT (.lf 17152065 17152065) (.lf 18280950 18536028))))) (.spC (.spT (.lf 23450867 23450867) (.lf 28473677 28473677)) (.spT (.lf 23436660 23436660) (.lf 28461101 28461101)))) (.spT (.spC (.spT (.spC (.spT (.lf 12118327 12118327) (.lf 14631163 14631163)) (.spT (.lf 12109465 12109465) (.lf 14622713 14622713))) (.spC (.spT (.lf 17143999 17143999) (.lf 18265802 18522483)) (.spT (.lf 17135961 17135961) (.lf 18265802 18513565)))) (.spT (.spC (.spT (.lf 12100628 12100628) (.lf 14614289 14614289)) (.spT (.lf 12091816 12091816) (.lf 14605892 14605892))) (.spC (.spT (.lf 17127951 17127951) (.lf 18251961 18504622)) (.spT (.lf 17119969 17119969) (.lf 18243036 18495697))))) (.spC (.spT (.lf 23422581 23422581) (.lf 28448664 28448664)) (.spT (.lf 23408629 23408629) (.lf 28436367 28436367)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩) (by decide +kernel) c4_B0b_sub_136_p0 c4_B0b_sub_136_p1) c4_B0b_sub_136_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩) (by decide +kernel) c4_B0b_sub_136_p3 c4_B0b_sub_136_p4) c4_B0b_sub_136_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩) (by decide +kernel) c4_B0b_sub_136_p6 c4_B0b_sub_136_p7) c4_B0b_sub_136_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩) (by decide +kernel) c4_B0b_sub_136_p9 c4_B0b_sub_136_p10) c4_B0b_sub_136_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12377070 12377070) (.lf 14878978 14878978)) (.spT (.lf 12367464 12367464) (.lf 14869741 14869741))) (.spC (.spT (.lf 17380885 17380885) (.lf 18493149 18759991)) (.spT (.lf 17372018 17372018) (.lf 18484123 18750966)))) (.spT (.spC (.spT (.lf 12357886 12357886) (.lf 14860534 14860534)) (.spT (.lf 12348336 12348336) (.lf 14851356 14851356))) (.spC (.spT (.lf 17363182 17363182) (.lf 18479329 18739513)) (.spT (.lf 17354377 17354377) (.lf 18470301 18730486))))) (.spC (.spT (.lf 23631678 23631678) (.lf 28635862 28635862)) (.spT (.lf 23615860 23615860) (.lf 28621528 28621528)))) (.spT (.spC (.spT (.spC (.spT (.lf 12338813 12338813) (.lf 14842208 14842208)) (.spT (.lf 12329318 12329318) (.lf 14833089 14833089))) (.spC (.spT (.lf 17345602 17345602) (.lf 18461270 18728117)) (.spT (.lf 17336859 17336859) (.lf 18452251 18719098)))) (.spT (.spC (.spT (.lf 12319851 12319851) (.lf 14823999 14823999)) (.spT (.lf 12310411 12310411) (.lf 14814938 14814938))) (.spC (.spT (.lf 17328146 17328146) (.lf 18443276 18702299)) (.spT (.lf 17319464 17319464) (.lf 18434266 18702299))))) (.spC (.spT (.lf 23600182 23600182) (.lf 28607347 28607347)) (.spT (.lf 23584643 23584643) (.lf 28593317 28593317))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12300999 12300999) (.lf 14805905 14805905)) (.spT (.lf 12291613 12291613) (.lf 14796902 14796902))) (.spC (.spT (.lf 17310812 17310812) (.lf 18434306 18693390)) (.spT (.lf 17302191 17302191) (.lf 18425309 18684393)))) (.spT (.spC (.spT (.lf 12282255 12282255) (.lf 14787927 14787927)) (.spT (.lf 12272924 12272924) (.lf 14778981 14778981))) (.spC (.spT (.lf 17293600 17293600) (.lf 18416321 18675385)) (.spT (.lf 17285039 17285039) (.lf 18407329 18666393))))) (.spC (.spT (.lf 23569242 23569242) (.lf 28579437 28579437)) (.spT (.lf 23553977 23553977) (.lf 28565707 28565707)))) (.spT (.spC (.spT (.spC (.spT (.lf 12263620 12263620) (.lf 14770064 14770064)) (.spT (.lf 12254342 12254342) (.lf 14761174 14761174))) (.spC (.spT (.lf 17276508 17276508) (.lf 18398336 18657462)) (.spT (.lf 17268006 17268006) (.lf 18389357 18648482)))) (.spT (.spC (.spT (.lf 12245091 12245091) (.lf 14752313 14752313)) (.spT (.lf 12235867 12235867) (.lf 14743480 14743480))) (.spC (.spT (.lf 17259535 17259535) (.lf 18380378 18639464)) (.spT (.lf 17251093 17251093) (.lf 18371408 18630494))))) (.spC (.spT (.lf 23538848 23538848) (.lf 28552124 28552124)) (.spT (.lf 23523854 23523854) (.lf 28538688 28538688)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12226669 12226669) (.lf 14734675 14734675)) (.spT (.lf 12217498 12217498) (.lf 14725898 14725898))) (.spC (.spT (.lf 17242681 17242681) (.lf 18362365 18621431)) (.spT (.lf 17234298 17234298) (.lf 18353403 18612470)))) (.spT (.spC (.spT (.lf 12208353 12208353) (.lf 14717149 14717149)) (.spT (.lf 12199234 12199234) (.lf 14708427 14708427))) (.spC (.spT (.lf 17225945 17225945) (.lf 18344433 18603460)) (.spT (.lf 17217621 17217621) (.lf 18335480 18594508))))) (.spC (.spT (.lf 23508993 23508993) (.lf 28525398 28525398)) (.spT (.lf 23494265 23494265) (.lf 28512253 28512253)))) (.spT (.spC (.spT (.spC (.spT (.lf 12190142 12190142) (.lf 14699733 14699733)) (.spT (.lf 12181075 12181075) (.lf 14691067 14691067))) (.spC (.spT (.lf 17209325 17209325) (.lf 18330606 18589710)) (.spT (.lf 17201059 17201059) (.lf 18321651 18580755)))) (.spT (.spC (.spT (.lf 12172034 12172034) (.lf 14682428 14682428)) (.spT (.lf 12163019 12163019) (.lf 14673816 14673816))) (.spC (.spT (.lf 17192822 17192822) (.lf 18312688 18571752)) (.spT (.lf 17184613 17184613) (.lf 18312688 18562806))))) (.spC (.spT (.lf 23479668 23479668) (.lf 28499252 28499252)) (.spT (.lf 23465203 23465203) (.lf 28486394 28486394))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12154030 12154030) (.lf 14665232 14665232)) (.spT (.lf 12145066 12145066) (.lf 14656674 14656674))) (.spC (.spT (.lf 17176434 17176434) (.lf 18303807 18554010)) (.spT (.lf 17168282 17168282) (.lf 18294865 18545068)))) (.spT (.spC (.spT (.lf 12136128 12136128) (.lf 14648144 14648144)) (.spT (.lf 12127215 12127215) (.lf 14639640 14639640))) (.spC (.spT (.lf 17160160 17160160) (.lf 18280950 18536028)) (.spT (.lf 17152065 17152065) (.lf 18280950 18536028))))) (.spC (.spT (.lf 23450867 23450867) (.lf 28473677 28473677)) (.spT (.lf 23436660 23436660) (.lf 28461101 28461101)))) (.spT (.spC (.spT (.spC (.spT (.lf 12118327 12118327) (.lf 14631163 14631163)) (.spT (.lf 12109465 12109465) (.lf 14622713 14622713))) (.spC (.spT (.lf 17143999 17143999) (.lf 18265802 18522483)) (.spT (.lf 17135961 17135961) (.lf 18265802 18513565)))) (.spT (.spC (.spT (.lf 12100628 12100628) (.lf 14614289 14614289)) (.spT (.lf 12091816 12091816) (.lf 14605892 14605892))) (.spC (.spT (.lf 17127951 17127951) (.lf 18251961 18504622)) (.spT (.lf 17119969 17119969) (.lf 18243036 18495697))))) (.spC (.spT (.lf 23422581 23422581) (.lf 28448664 28448664)) (.spT (.lf 23408629 23408629) (.lf 28436367 28436367)))))) = true) :=
  ⟨c4_B0b_sub_135, c4_B0b_sub_136⟩
