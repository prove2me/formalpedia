-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:14:40.050701+00:00
-- url     : https://prove2.me/submissions/83b9e74d-80de-49e5-a840-88f625faf2dd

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

private theorem c4_B8_sub_62_p0 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12605107 17116918) (.lf 14939386 20209838)) (.spT (.lf 12644923 17092282) (.lf 14917513 20180674))) (.lf 24074195 32645712)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p1 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12580506 17064576) (.lf 14910229 20151460)) (.spT (.lf 12632575 17044232) (.lf 14902945 20129608))) (.lf 24050685 32582473)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p2 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12555941 17009251) (.lf 14881115 20090107)) (.spT (.lf 12601728 16983144) (.lf 14866554 20060985))) (.lf 24038953 32522337)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p3 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12595601 16956300) (.lf 14859327 20032645)) (.spT (.lf 12525290 16872244) (.lf 14844788 20003566))) (.lf 24003757 32446673)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p4 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12513073 16853425) (.lf 14830308 19981693)) (.spT (.lf 12513073 16824374) (.lf 14830308 19952642))) (.lf 23980344 32383612)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p5 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12494716 16799105) (.lf 14808552 19922784)) (.spT (.lf 12482466 16773131) (.lf 14794034 19893748))) (.lf 23968640 32333169)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p6 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12479704 16744653) (.lf 14790761 19864579)) (.spT (.lf 12467529 16718837) (.lf 14776331 19835719))) (.lf 23945234 32270207)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p7 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12451991 16693539) (.lf 14757916 19806537)) (.spT (.lf 12451991 16679197) (.lf 14757916 19792195))) (.lf 23921861 32207338)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p8 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12439837 16645872) (.lf 14743510 19755832)) (.spT (.lf 12427748 16620239) (.lf 14729182 19727176))) (.lf 24049767 32144528)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p9 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12415617 16601273) (.lf 14714805 19705177)) (.spT (.lf 12409578 16574155) (.lf 14707648 19676549))) (.lf 24026292 32081781)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p10 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12397480 16547331) (.lf 14693310 19646701)) (.spT (.lf 12391444 16527379) (.lf 14686156 19625240))) (.lf 24014555 32031565)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p11 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12385385 16509243) (.lf 14678975 19605590)) (.spT (.lf 12316041 16476526) (.lf 14664682 19569857))) (.lf 23991126 31978372)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p12 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12304011 16450502) (.lf 14650357 19540812)) (.spT (.lf 12292019 16424956) (.lf 14636078 19512254))) (.lf 23967691 31915787)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p13 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12286020 16410961) (.lf 14628935 19496752)) (.spT (.lf 12280027 16383922) (.lf 14621799 19468207))) (.lf 23955994 31865687)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p14 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12268049 16361015) (.lf 14607537 19442293)) (.spT (.lf 12268049 16339638) (.lf 14607537 19420916))) (.lf 23920954 31875485)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_62_p15 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12250096 16260590) (.lf 14586161 19394336)) (.spT (.lf 12244114 16290581) (.lf 14579038 19365847))) (.lf 23909273 31825422)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_62 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12605107 17116918) (.lf 14939386 20209838)) (.spT (.lf 12644923 17092282) (.lf 14917513 20180674))) (.lf 24074195 32645712)) (.spT (.spC (.spT (.lf 12580506 17064576) (.lf 14910229 20151460)) (.spT (.lf 12632575 17044232) (.lf 14902945 20129608))) (.lf 24050685 32582473))) (.spC (.spT (.spC (.spT (.lf 12555941 17009251) (.lf 14881115 20090107)) (.spT (.lf 12601728 16983144) (.lf 14866554 20060985))) (.lf 24038953 32522337)) (.spT (.spC (.spT (.lf 12595601 16956300) (.lf 14859327 20032645)) (.spT (.lf 12525290 16872244) (.lf 14844788 20003566))) (.lf 24003757 32446673)))) (.spC (.spC (.spT (.spC (.spT (.lf 12513073 16853425) (.lf 14830308 19981693)) (.spT (.lf 12513073 16824374) (.lf 14830308 19952642))) (.lf 23980344 32383612)) (.spT (.spC (.spT (.lf 12494716 16799105) (.lf 14808552 19922784)) (.spT (.lf 12482466 16773131) (.lf 14794034 19893748))) (.lf 23968640 32333169))) (.spC (.spT (.spC (.spT (.lf 12479704 16744653) (.lf 14790761 19864579)) (.spT (.lf 12467529 16718837) (.lf 14776331 19835719))) (.lf 23945234 32270207)) (.spT (.spC (.spT (.lf 12451991 16693539) (.lf 14757916 19806537)) (.spT (.lf 12451991 16679197) (.lf 14757916 19792195))) (.lf 23921861 32207338))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12439837 16645872) (.lf 14743510 19755832)) (.spT (.lf 12427748 16620239) (.lf 14729182 19727176))) (.lf 24049767 32144528)) (.spT (.spC (.spT (.lf 12415617 16601273) (.lf 14714805 19705177)) (.spT (.lf 12409578 16574155) (.lf 14707648 19676549))) (.lf 24026292 32081781))) (.spC (.spT (.spC (.spT (.lf 12397480 16547331) (.lf 14693310 19646701)) (.spT (.lf 12391444 16527379) (.lf 14686156 19625240))) (.lf 24014555 32031565)) (.spT (.spC (.spT (.lf 12385385 16509243) (.lf 14678975 19605590)) (.spT (.lf 12316041 16476526) (.lf 14664682 19569857))) (.lf 23991126 31978372)))) (.spC (.spC (.spT (.spC (.spT (.lf 12304011 16450502) (.lf 14650357 19540812)) (.spT (.lf 12292019 16424956) (.lf 14636078 19512254))) (.lf 23967691 31915787)) (.spT (.spC (.spT (.lf 12286020 16410961) (.lf 14628935 19496752)) (.spT (.lf 12280027 16383922) (.lf 14621799 19468207))) (.lf 23955994 31865687))) (.spC (.spT (.spC (.spT (.lf 12268049 16361015) (.lf 14607537 19442293)) (.spT (.lf 12268049 16339638) (.lf 14607537 19420916))) (.lf 23920954 31875485)) (.spT (.spC (.spT (.lf 12250096 16260590) (.lf 14586161 19394336)) (.spT (.lf 12244114 16290581) (.lf 14579038 19365847))) (.lf 23909273 31825422)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) c4_B8_sub_62_p0 c4_B8_sub_62_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) c4_B8_sub_62_p2 c4_B8_sub_62_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) c4_B8_sub_62_p4 c4_B8_sub_62_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) c4_B8_sub_62_p6 c4_B8_sub_62_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) c4_B8_sub_62_p8 c4_B8_sub_62_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) c4_B8_sub_62_p10 c4_B8_sub_62_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) c4_B8_sub_62_p12 c4_B8_sub_62_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) c4_B8_sub_62_p14 c4_B8_sub_62_p15))))

private theorem c4_B8_sub_63_p0 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 38635406 55714552) (.lf 38635406 55714552)) (.spC (.lf 38484780 55187363) (.lf 38484780 55187363))) (.spC (.spC (.lf 38334741 54662226) (.lf 38334741 54662226)) (.spC (.lf 38185288 54176503) (.lf 38185288 54176503)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_63_p1 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 38111720 53733353) (.lf 38111720 53733353)) (.spC (.lf 38037283 53286732) (.lf 38037283 53286732))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_63_p2 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 37963425 52935401) (.lf 37963425 52935401)) (.spC (.lf 37889278 52583201) (.spC (.lf 37889278 52472197) (.lf 37889278 52472197)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_63_p3 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 37871696 52309700) (.lf 37871696 52309700)) (.spC (.lf 37853213 52161836) (.lf 37853213 52161836))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_63_p4 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 37834730 51995453) (.spT (.lf 33400973 45751244) (.lf 37834730 51958505))) (.spC (.spT (.lf 33384664 45680361) (.lf 37816256 51884591)) (.spT (.lf 33384664 45606502) (.lf 37816256 51810731)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_63_p5 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33384688 45532817) (.lf 37816283 51737051)) (.spT (.lf 33384688 45477422) (.lf 37816283 51681656))) (.spC (.spT (.lf 33384688 45403563) (.lf 37816283 51607797)) (.spT (.lf 33368387 45332732) (.lf 37797819 51533937)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_63_p6 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33368387 45258827) (.lf 37797819 51460032)) (.spT (.lf 33368387 45203459) (.lf 37797819 51404664))) (.spC (.spT (.lf 33368387 45129635) (.lf 37797819 51330840)) (.spT (.lf 33368387 45074267) (.lf 37797819 51275472)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_63_p7 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33368387 45000317) (.lf 37797819 51201522)) (.spT (.lf 33368387 44944949) (.lf 37797819 51146154))) (.spC (.spT (.lf 33368387 44889581) (.lf 37797819 51090786)) (.spT (.lf 33236960 44831186) (.lf 37816274 51035418)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_63_p8 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33236968 44775753) (.lf 37816283 50979987)) (.spT (.lf 33236968 44720358) (.lf 37816283 50924592))) (.spC (.spT (.lf 33236968 44664963) (.lf 37816283 50869197)) (.spT (.lf 33236968 44591103) (.lf 37816283 50795337)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_63_p9 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33253197 44551189) (.lf 37834748 50758452)) (.spT (.lf 33253197 44495767) (.lf 37834748 50703030))) (.spC (.spT (.lf 33253189 44440356) (.lf 37834739 50647617)) (.spT (.lf 33269434 44381874) (.lf 37853222 50592168)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_63_p10 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33269426 44345072) (.lf 37853213 50555365)) (.spT (.lf 33285671 44286590) (.lf 37871696 50499916))) (.spC (.spT (.lf 33285671 44231150) (.lf 37871696 50444476)) (.spT (.lf 33153915 44191132) (.lf 37890189 50407492)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_63 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 38635406 55714552) (.lf 38635406 55714552)) (.spC (.lf 38484780 55187363) (.lf 38484780 55187363))) (.spC (.spC (.lf 38334741 54662226) (.lf 38334741 54662226)) (.spC (.lf 38185288 54176503) (.lf 38185288 54176503)))) (.spC (.spC (.spC (.lf 38111720 53733353) (.lf 38111720 53733353)) (.spC (.lf 38037283 53286732) (.lf 38037283 53286732))) (.spC (.spC (.lf 37963425 52935401) (.lf 37963425 52935401)) (.spC (.lf 37889278 52583201) (.spC (.lf 37889278 52472197) (.lf 37889278 52472197)))))) (.spC (.spC (.spC (.spC (.spC (.lf 37871696 52309700) (.lf 37871696 52309700)) (.spC (.lf 37853213 52161836) (.lf 37853213 52161836))) (.spC (.spC (.lf 37834730 51995453) (.spT (.lf 33400973 45751244) (.lf 37834730 51958505))) (.spC (.spT (.lf 33384664 45680361) (.lf 37816256 51884591)) (.spT (.lf 33384664 45606502) (.lf 37816256 51810731))))) (.spC (.spC (.spC (.spT (.lf 33384688 45532817) (.lf 37816283 51737051)) (.spT (.lf 33384688 45477422) (.lf 37816283 51681656))) (.spC (.spT (.lf 33384688 45403563) (.lf 37816283 51607797)) (.spT (.lf 33368387 45332732) (.lf 37797819 51533937)))) (.spC (.spC (.spT (.lf 33368387 45258827) (.lf 37797819 51460032)) (.spT (.lf 33368387 45203459) (.lf 37797819 51404664))) (.spC (.spT (.lf 33368387 45129635) (.lf 37797819 51330840)) (.spT (.lf 33368387 45074267) (.lf 37797819 51275472)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33368387 45000317) (.lf 37797819 51201522)) (.spT (.lf 33368387 44944949) (.lf 37797819 51146154))) (.spC (.spT (.lf 33368387 44889581) (.lf 37797819 51090786)) (.spT (.lf 33236960 44831186) (.lf 37816274 51035418)))) (.spC (.spC (.spT (.lf 33236968 44775753) (.lf 37816283 50979987)) (.spT (.lf 33236968 44720358) (.lf 37816283 50924592))) (.spC (.spT (.lf 33236968 44664963) (.lf 37816283 50869197)) (.spT (.lf 33236968 44591103) (.lf 37816283 50795337))))) (.spC (.spC (.spC (.spT (.lf 33253197 44551189) (.lf 37834748 50758452)) (.spT (.lf 33253197 44495767) (.lf 37834748 50703030))) (.spC (.spT (.lf 33253189 44440356) (.lf 37834739 50647617)) (.spT (.lf 33269434 44381874) (.lf 37853222 50592168)))) (.spC (.spC (.spT (.lf 33269426 44345072) (.lf 37853213 50555365)) (.spT (.lf 33285671 44286590) (.lf 37871696 50499916))) (.spC (.spT (.lf 33285671 44231150) (.lf 37871696 50444476)) (.spT (.lf 33153915 44191132) (.lf 37890189 50407492)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B8_sub_63_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B8_sub_63_p1 c4_B8_sub_63_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B8_sub_63_p3 c4_B8_sub_63_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B8_sub_63_p5 c4_B8_sub_63_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B8_sub_63_p7 c4_B8_sub_63_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B8_sub_63_p9 c4_B8_sub_63_p10))))

private theorem c4_B8_sub_64_p0 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56135763 81291620) (.lf 64879257 93963350)) (.spT (.lf 56080943 80923843) (.lf 64815898 93583198))) (.spC (.spT (.lf 55954350 80607359) (.lf 64815898 93266714)) (.spT (.lf 55899760 80240300) (.lf 64752663 92887304)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_64_p1 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55872598 79963089) (.lf 64721200 92603949)) (.spT (.lf 55845330 79621805) (.lf 64689613 92256495))) (.spC (.spT (.lf 55818062 79343632) (.lf 64658027 91972152)) (.spT (.lf 55818062 79091061) (.lf 64658027 91719582)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_64_p2 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55818035 78806416) (.lf 64657996 91434931)) (.spT (.lf 55818035 78553846) (.lf 64657996 91182361))) (.spC (.spT (.lf 55818035 78554093) (.lf 64657996 90930037)) (.spT (.lf 55818035 78333094) (.lf 64657996 90709038)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_64_p3 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55818062 78080101) (.lf 64658027 90456051)) (.spT (.lf 55845330 77852948) (.lf 64689613 90234944))) (.spC (.spT (.lf 55872572 77657480) (.lf 64721169 90045516)) (.spT (.lf 55899867 77461723) (.lf 64752787 89855811)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_64_p4 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55925911 77269350) (.lf 64782956 89669212)) (.spT (.lf 55727221 77067446) (.lf 64846221 89479418))) (.spC (.spT (.lf 55980526 76877591) (.lf 64846221 89289563)) (.spT (.lf 55781669 76707071) (.lf 64909578 89131169)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_64_p5 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 55808999 76542342) (.lf 64941381 88972528)) (.spT (.lf 55863553 76371488) (.lf 65004862 88813825))) (.spC (.spT (.lf 55918107 76232467) (.lf 65068343 88686955)) (.spT (.lf 55972715 76061447) (.lf 65131887 88528097)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_64_p6 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56027163 75921981) (.lf 65195245 88400759)) (.spT (.lf 56081877 75909920) (.lf 65258912 88273424))) (.spC (.spT (.lf 56136592 75802263) (.lf 65322579 88177830)) (.spT (.lf 56191466 75662458) (.lf 65386433 88050122)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_64_p7 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56273510 75548838) (.lf 65481903 87954590)) (.spT (.lf 56355982 75434689) (.lf 65577871 87858622))) (.spC (.spT (.lf 56411125 75326378) (.lf 65642037 87762467)) (.spT (.lf 56493840 75211894) (.lf 65738286 87666217)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_64 :
    evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 56135763 81291620) (.lf 64879257 93963350)) (.spT (.lf 56080943 80923843) (.lf 64815898 93583198))) (.spC (.spT (.lf 55954350 80607359) (.lf 64815898 93266714)) (.spT (.lf 55899760 80240300) (.lf 64752663 92887304)))) (.spC (.spC (.spT (.lf 55872598 79963089) (.lf 64721200 92603949)) (.spT (.lf 55845330 79621805) (.lf 64689613 92256495))) (.spC (.spT (.lf 55818062 79343632) (.lf 64658027 91972152)) (.spT (.lf 55818062 79091061) (.lf 64658027 91719582))))) (.spC (.spC (.spC (.spT (.lf 55818035 78806416) (.lf 64657996 91434931)) (.spT (.lf 55818035 78553846) (.lf 64657996 91182361))) (.spC (.spT (.lf 55818035 78554093) (.lf 64657996 90930037)) (.spT (.lf 55818035 78333094) (.lf 64657996 90709038)))) (.spC (.spC (.spT (.lf 55818062 78080101) (.lf 64658027 90456051)) (.spT (.lf 55845330 77852948) (.lf 64689613 90234944))) (.spC (.spT (.lf 55872572 77657480) (.lf 64721169 90045516)) (.spT (.lf 55899867 77461723) (.lf 64752787 89855811)))))) (.spC (.spC (.spC (.spC (.spT (.lf 55925911 77269350) (.lf 64782956 89669212)) (.spT (.lf 55727221 77067446) (.lf 64846221 89479418))) (.spC (.spT (.lf 55980526 76877591) (.lf 64846221 89289563)) (.spT (.lf 55781669 76707071) (.lf 64909578 89131169)))) (.spC (.spC (.spT (.lf 55808999 76542342) (.lf 64941381 88972528)) (.spT (.lf 55863553 76371488) (.lf 65004862 88813825))) (.spC (.spT (.lf 55918107 76232467) (.lf 65068343 88686955)) (.spT (.lf 55972715 76061447) (.lf 65131887 88528097))))) (.spC (.spC (.spC (.spT (.lf 56027163 75921981) (.lf 65195245 88400759)) (.spT (.lf 56081877 75909920) (.lf 65258912 88273424))) (.spC (.spT (.lf 56136592 75802263) (.lf 65322579 88177830)) (.spT (.lf 56191466 75662458) (.lf 65386433 88050122)))) (.spC (.spC (.spT (.lf 56273510 75548838) (.lf 65481903 87954590)) (.spT (.lf 56355982 75434689) (.lf 65577871 87858622))) (.spC (.spT (.lf 56411125 75326378) (.lf 65642037 87762467)) (.spT (.lf 56493840 75211894) (.lf 65738286 87666217))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B8_sub_64_p0 c4_B8_sub_64_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B8_sub_64_p2 c4_B8_sub_64_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B8_sub_64_p4 c4_B8_sub_64_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B8_sub_64_p6 c4_B8_sub_64_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12605107 17116918) (.lf 14939386 20209838)) (.spT (.lf 12644923 17092282) (.lf 14917513 20180674))) (.lf 24074195 32645712)) (.spT (.spC (.spT (.lf 12580506 17064576) (.lf 14910229 20151460)) (.spT (.lf 12632575 17044232) (.lf 14902945 20129608))) (.lf 24050685 32582473))) (.spC (.spT (.spC (.spT (.lf 12555941 17009251) (.lf 14881115 20090107)) (.spT (.lf 12601728 16983144) (.lf 14866554 20060985))) (.lf 24038953 32522337)) (.spT (.spC (.spT (.lf 12595601 16956300) (.lf 14859327 20032645)) (.spT (.lf 12525290 16872244) (.lf 14844788 20003566))) (.lf 24003757 32446673)))) (.spC (.spC (.spT (.spC (.spT (.lf 12513073 16853425) (.lf 14830308 19981693)) (.spT (.lf 12513073 16824374) (.lf 14830308 19952642))) (.lf 23980344 32383612)) (.spT (.spC (.spT (.lf 12494716 16799105) (.lf 14808552 19922784)) (.spT (.lf 12482466 16773131) (.lf 14794034 19893748))) (.lf 23968640 32333169))) (.spC (.spT (.spC (.spT (.lf 12479704 16744653) (.lf 14790761 19864579)) (.spT (.lf 12467529 16718837) (.lf 14776331 19835719))) (.lf 23945234 32270207)) (.spT (.spC (.spT (.lf 12451991 16693539) (.lf 14757916 19806537)) (.spT (.lf 12451991 16679197) (.lf 14757916 19792195))) (.lf 23921861 32207338))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12439837 16645872) (.lf 14743510 19755832)) (.spT (.lf 12427748 16620239) (.lf 14729182 19727176))) (.lf 24049767 32144528)) (.spT (.spC (.spT (.lf 12415617 16601273) (.lf 14714805 19705177)) (.spT (.lf 12409578 16574155) (.lf 14707648 19676549))) (.lf 24026292 32081781))) (.spC (.spT (.spC (.spT (.lf 12397480 16547331) (.lf 14693310 19646701)) (.spT (.lf 12391444 16527379) (.lf 14686156 19625240))) (.lf 24014555 32031565)) (.spT (.spC (.spT (.lf 12385385 16509243) (.lf 14678975 19605590)) (.spT (.lf 12316041 16476526) (.lf 14664682 19569857))) (.lf 23991126 31978372)))) (.spC (.spC (.spT (.spC (.spT (.lf 12304011 16450502) (.lf 14650357 19540812)) (.spT (.lf 12292019 16424956) (.lf 14636078 19512254))) (.lf 23967691 31915787)) (.spT (.spC (.spT (.lf 12286020 16410961) (.lf 14628935 19496752)) (.spT (.lf 12280027 16383922) (.lf 14621799 19468207))) (.lf 23955994 31865687))) (.spC (.spT (.spC (.spT (.lf 12268049 16361015) (.lf 14607537 19442293)) (.spT (.lf 12268049 16339638) (.lf 14607537 19420916))) (.lf 23920954 31875485)) (.spT (.spC (.spT (.lf 12250096 16260590) (.lf 14586161 19394336)) (.spT (.lf 12244114 16290581) (.lf 14579038 19365847))) (.lf 23909273 31825422)))))) = true) ∧
    (evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 38635406 55714552) (.lf 38635406 55714552)) (.spC (.lf 38484780 55187363) (.lf 38484780 55187363))) (.spC (.spC (.lf 38334741 54662226) (.lf 38334741 54662226)) (.spC (.lf 38185288 54176503) (.lf 38185288 54176503)))) (.spC (.spC (.spC (.lf 38111720 53733353) (.lf 38111720 53733353)) (.spC (.lf 38037283 53286732) (.lf 38037283 53286732))) (.spC (.spC (.lf 37963425 52935401) (.lf 37963425 52935401)) (.spC (.lf 37889278 52583201) (.spC (.lf 37889278 52472197) (.lf 37889278 52472197)))))) (.spC (.spC (.spC (.spC (.spC (.lf 37871696 52309700) (.lf 37871696 52309700)) (.spC (.lf 37853213 52161836) (.lf 37853213 52161836))) (.spC (.spC (.lf 37834730 51995453) (.spT (.lf 33400973 45751244) (.lf 37834730 51958505))) (.spC (.spT (.lf 33384664 45680361) (.lf 37816256 51884591)) (.spT (.lf 33384664 45606502) (.lf 37816256 51810731))))) (.spC (.spC (.spC (.spT (.lf 33384688 45532817) (.lf 37816283 51737051)) (.spT (.lf 33384688 45477422) (.lf 37816283 51681656))) (.spC (.spT (.lf 33384688 45403563) (.lf 37816283 51607797)) (.spT (.lf 33368387 45332732) (.lf 37797819 51533937)))) (.spC (.spC (.spT (.lf 33368387 45258827) (.lf 37797819 51460032)) (.spT (.lf 33368387 45203459) (.lf 37797819 51404664))) (.spC (.spT (.lf 33368387 45129635) (.lf 37797819 51330840)) (.spT (.lf 33368387 45074267) (.lf 37797819 51275472)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33368387 45000317) (.lf 37797819 51201522)) (.spT (.lf 33368387 44944949) (.lf 37797819 51146154))) (.spC (.spT (.lf 33368387 44889581) (.lf 37797819 51090786)) (.spT (.lf 33236960 44831186) (.lf 37816274 51035418)))) (.spC (.spC (.spT (.lf 33236968 44775753) (.lf 37816283 50979987)) (.spT (.lf 33236968 44720358) (.lf 37816283 50924592))) (.spC (.spT (.lf 33236968 44664963) (.lf 37816283 50869197)) (.spT (.lf 33236968 44591103) (.lf 37816283 50795337))))) (.spC (.spC (.spC (.spT (.lf 33253197 44551189) (.lf 37834748 50758452)) (.spT (.lf 33253197 44495767) (.lf 37834748 50703030))) (.spC (.spT (.lf 33253189 44440356) (.lf 37834739 50647617)) (.spT (.lf 33269434 44381874) (.lf 37853222 50592168)))) (.spC (.spC (.spT (.lf 33269426 44345072) (.lf 37853213 50555365)) (.spT (.lf 33285671 44286590) (.lf 37871696 50499916))) (.spC (.spT (.lf 33285671 44231150) (.lf 37871696 50444476)) (.spT (.lf 33153915 44191132) (.lf 37890189 50407492)))))))) = true) ∧
    (evalC4Tree fn4_B8_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 56135763 81291620) (.lf 64879257 93963350)) (.spT (.lf 56080943 80923843) (.lf 64815898 93583198))) (.spC (.spT (.lf 55954350 80607359) (.lf 64815898 93266714)) (.spT (.lf 55899760 80240300) (.lf 64752663 92887304)))) (.spC (.spC (.spT (.lf 55872598 79963089) (.lf 64721200 92603949)) (.spT (.lf 55845330 79621805) (.lf 64689613 92256495))) (.spC (.spT (.lf 55818062 79343632) (.lf 64658027 91972152)) (.spT (.lf 55818062 79091061) (.lf 64658027 91719582))))) (.spC (.spC (.spC (.spT (.lf 55818035 78806416) (.lf 64657996 91434931)) (.spT (.lf 55818035 78553846) (.lf 64657996 91182361))) (.spC (.spT (.lf 55818035 78554093) (.lf 64657996 90930037)) (.spT (.lf 55818035 78333094) (.lf 64657996 90709038)))) (.spC (.spC (.spT (.lf 55818062 78080101) (.lf 64658027 90456051)) (.spT (.lf 55845330 77852948) (.lf 64689613 90234944))) (.spC (.spT (.lf 55872572 77657480) (.lf 64721169 90045516)) (.spT (.lf 55899867 77461723) (.lf 64752787 89855811)))))) (.spC (.spC (.spC (.spC (.spT (.lf 55925911 77269350) (.lf 64782956 89669212)) (.spT (.lf 55727221 77067446) (.lf 64846221 89479418))) (.spC (.spT (.lf 55980526 76877591) (.lf 64846221 89289563)) (.spT (.lf 55781669 76707071) (.lf 64909578 89131169)))) (.spC (.spC (.spT (.lf 55808999 76542342) (.lf 64941381 88972528)) (.spT (.lf 55863553 76371488) (.lf 65004862 88813825))) (.spC (.spT (.lf 55918107 76232467) (.lf 65068343 88686955)) (.spT (.lf 55972715 76061447) (.lf 65131887 88528097))))) (.spC (.spC (.spC (.spT (.lf 56027163 75921981) (.lf 65195245 88400759)) (.spT (.lf 56081877 75909920) (.lf 65258912 88273424))) (.spC (.spT (.lf 56136592 75802263) (.lf 65322579 88177830)) (.spT (.lf 56191466 75662458) (.lf 65386433 88050122)))) (.spC (.spC (.spT (.lf 56273510 75548838) (.lf 65481903 87954590)) (.spT (.lf 56355982 75434689) (.lf 65577871 87858622))) (.spC (.spT (.lf 56411125 75326378) (.lf 65642037 87762467)) (.spT (.lf 56493840 75211894) (.lf 65738286 87666217))))))) = true) :=
  ⟨c4_B8_sub_62, c4_B8_sub_63, c4_B8_sub_64⟩
