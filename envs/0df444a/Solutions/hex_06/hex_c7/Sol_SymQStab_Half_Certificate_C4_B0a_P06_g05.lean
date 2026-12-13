-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P06_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:45:42.043578+00:00
-- url     : https://prove2.me/submissions/289c1fdc-95af-44f5-9fb7-c9ff52d081ac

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_106_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10865118 10865118) (.lf 13367285 13367285)) (.spT (.lf 10847924 10847924) (.lf 13349431 13349431))) (.spC (.spT (.lf 15869453 15869453) (.lf 17064786 17173165)) (.spT (.lf 15850938 15850938) (.lf 17048122 17156500)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_106_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10830812 10830812) (.lf 13331665 13331665)) (.spT (.lf 10813779 10813779) (.lf 13313986 13313986))) (.spC (.spT (.lf 15832518 15832518) (.lf 17031416 17140944)) (.spT (.lf 15814192 15814192) (.lf 17006480 17116007)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_106_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22114774 22114774) (.lf 27118446 27118446)) (.spT (.lf 22074665 22074665) (.lf 27075723 27075723))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_106_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10796826 10796826) (.lf 13296393 13296393)) (.spT (.lf 10779953 10779953) (.lf 13278887 13278887))) (.spC (.spT (.lf 15795960 15795960) (.lf 16989953 17099612)) (.spT (.lf 15777820 15777820) (.lf 16973361 17083020)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_106_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10763158 10763158) (.lf 13261465 13261465)) (.spT (.lf 10746440 10746440) (.lf 13244129 13244129))) (.spC (.spT (.lf 15759773 15759773) (.lf 16956672 17065062)) (.spT (.lf 15741818 15741818) (.lf 16940129 17048519)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_106_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22035002 22035002) (.lf 27033501 27033501)) (.spT (.lf 21995778 21995778) (.lf 26991773 26991773))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_106_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10729801 10729801) (.lf 13226877 13226877)) (.spT (.lf 10713238 10713238) (.lf 13209709 13209709))) (.spC (.spT (.lf 15723954 15723954) (.lf 16920670 17024686)) (.spT (.lf 15706180 15706180) (.lf 16904162 17008178)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_106_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10696752 10696752) (.lf 13192624 13192624)) (.spT (.lf 10680342 10680342) (.lf 13175621 13175621))) (.spC (.spT (.lf 15688496 15688496) (.lf 16887614 16991581)) (.spT (.lf 15670901 15670901) (.lf 16862912 16966879)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_106_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21956988 21956988) (.lf 26950534 26950534)) (.spT (.lf 21918625 21918625) (.lf 26909776 26909776))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_106_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10664007 10664007) (.lf 13158701 13158701)) (.spT (.lf 10647747 10647747) (.lf 13141862 13141862))) (.spC (.spT (.lf 15653395 15653395) (.lf 16846684 16955048)) (.spT (.lf 15635977 15635977) (.lf 16830232 16938597)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_106_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10631561 10631561) (.lf 13125104 13125104)) (.spT (.lf 10615450 10615450) (.lf 13108426 13108426))) (.spC (.spT (.lf 15618646 15618646) (.lf 16813840 16922157)) (.spT (.lf 15601402 15601402) (.lf 16797428 16905745)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_106_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21880684 21880684) (.lf 26869492 26869492)) (.spT (.lf 21843160 21843160) (.lf 26829677 26829677))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_106 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10865118 10865118) (.lf 13367285 13367285)) (.spT (.lf 10847924 10847924) (.lf 13349431 13349431))) (.spC (.spT (.lf 15869453 15869453) (.lf 17064786 17173165)) (.spT (.lf 15850938 15850938) (.lf 17048122 17156500)))) (.spT (.spC (.spT (.lf 10830812 10830812) (.lf 13331665 13331665)) (.spT (.lf 10813779 10813779) (.lf 13313986 13313986))) (.spC (.spT (.lf 15832518 15832518) (.lf 17031416 17140944)) (.spT (.lf 15814192 15814192) (.lf 17006480 17116007))))) (.spC (.spT (.lf 22114774 22114774) (.lf 27118446 27118446)) (.spT (.lf 22074665 22074665) (.lf 27075723 27075723)))) (.spT (.spC (.spT (.spC (.spT (.lf 10796826 10796826) (.lf 13296393 13296393)) (.spT (.lf 10779953 10779953) (.lf 13278887 13278887))) (.spC (.spT (.lf 15795960 15795960) (.lf 16989953 17099612)) (.spT (.lf 15777820 15777820) (.lf 16973361 17083020)))) (.spT (.spC (.spT (.lf 10763158 10763158) (.lf 13261465 13261465)) (.spT (.lf 10746440 10746440) (.lf 13244129 13244129))) (.spC (.spT (.lf 15759773 15759773) (.lf 16956672 17065062)) (.spT (.lf 15741818 15741818) (.lf 16940129 17048519))))) (.spC (.spT (.lf 22035002 22035002) (.lf 27033501 27033501)) (.spT (.lf 21995778 21995778) (.lf 26991773 26991773))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10729801 10729801) (.lf 13226877 13226877)) (.spT (.lf 10713238 10713238) (.lf 13209709 13209709))) (.spC (.spT (.lf 15723954 15723954) (.lf 16920670 17024686)) (.spT (.lf 15706180 15706180) (.lf 16904162 17008178)))) (.spT (.spC (.spT (.lf 10696752 10696752) (.lf 13192624 13192624)) (.spT (.lf 10680342 10680342) (.lf 13175621 13175621))) (.spC (.spT (.lf 15688496 15688496) (.lf 16887614 16991581)) (.spT (.lf 15670901 15670901) (.lf 16862912 16966879))))) (.spC (.spT (.lf 21956988 21956988) (.lf 26950534 26950534)) (.spT (.lf 21918625 21918625) (.lf 26909776 26909776)))) (.spT (.spC (.spT (.spC (.spT (.lf 10664007 10664007) (.lf 13158701 13158701)) (.spT (.lf 10647747 10647747) (.lf 13141862 13141862))) (.spC (.spT (.lf 15653395 15653395) (.lf 16846684 16955048)) (.spT (.lf 15635977 15635977) (.lf 16830232 16938597)))) (.spT (.spC (.spT (.lf 10631561 10631561) (.lf 13125104 13125104)) (.spT (.lf 10615450 10615450) (.lf 13108426 13108426))) (.spC (.spT (.lf 15618646 15618646) (.lf 16813840 16922157)) (.spT (.lf 15601402 15601402) (.lf 16797428 16905745))))) (.spC (.spT (.lf 21880684 21880684) (.lf 26869492 26869492)) (.spT (.lf 21843160 21843160) (.lf 26829677 26829677)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩) (by decide +kernel) c4_B0a_sub_106_p0 c4_B0a_sub_106_p1) c4_B0a_sub_106_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩) (by decide +kernel) c4_B0a_sub_106_p3 c4_B0a_sub_106_p4) c4_B0a_sub_106_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩) (by decide +kernel) c4_B0a_sub_106_p6 c4_B0a_sub_106_p7) c4_B0a_sub_106_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩) (by decide +kernel) c4_B0a_sub_106_p9 c4_B0a_sub_106_p10) c4_B0a_sub_106_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10865118 10865118) (.lf 13367285 13367285)) (.spT (.lf 10847924 10847924) (.lf 13349431 13349431))) (.spC (.spT (.lf 15869453 15869453) (.lf 17064786 17173165)) (.spT (.lf 15850938 15850938) (.lf 17048122 17156500)))) (.spT (.spC (.spT (.lf 10830812 10830812) (.lf 13331665 13331665)) (.spT (.lf 10813779 10813779) (.lf 13313986 13313986))) (.spC (.spT (.lf 15832518 15832518) (.lf 17031416 17140944)) (.spT (.lf 15814192 15814192) (.lf 17006480 17116007))))) (.spC (.spT (.lf 22114774 22114774) (.lf 27118446 27118446)) (.spT (.lf 22074665 22074665) (.lf 27075723 27075723)))) (.spT (.spC (.spT (.spC (.spT (.lf 10796826 10796826) (.lf 13296393 13296393)) (.spT (.lf 10779953 10779953) (.lf 13278887 13278887))) (.spC (.spT (.lf 15795960 15795960) (.lf 16989953 17099612)) (.spT (.lf 15777820 15777820) (.lf 16973361 17083020)))) (.spT (.spC (.spT (.lf 10763158 10763158) (.lf 13261465 13261465)) (.spT (.lf 10746440 10746440) (.lf 13244129 13244129))) (.spC (.spT (.lf 15759773 15759773) (.lf 16956672 17065062)) (.spT (.lf 15741818 15741818) (.lf 16940129 17048519))))) (.spC (.spT (.lf 22035002 22035002) (.lf 27033501 27033501)) (.spT (.lf 21995778 21995778) (.lf 26991773 26991773))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10729801 10729801) (.lf 13226877 13226877)) (.spT (.lf 10713238 10713238) (.lf 13209709 13209709))) (.spC (.spT (.lf 15723954 15723954) (.lf 16920670 17024686)) (.spT (.lf 15706180 15706180) (.lf 16904162 17008178)))) (.spT (.spC (.spT (.lf 10696752 10696752) (.lf 13192624 13192624)) (.spT (.lf 10680342 10680342) (.lf 13175621 13175621))) (.spC (.spT (.lf 15688496 15688496) (.lf 16887614 16991581)) (.spT (.lf 15670901 15670901) (.lf 16862912 16966879))))) (.spC (.spT (.lf 21956988 21956988) (.lf 26950534 26950534)) (.spT (.lf 21918625 21918625) (.lf 26909776 26909776)))) (.spT (.spC (.spT (.spC (.spT (.lf 10664007 10664007) (.lf 13158701 13158701)) (.spT (.lf 10647747 10647747) (.lf 13141862 13141862))) (.spC (.spT (.lf 15653395 15653395) (.lf 16846684 16955048)) (.spT (.lf 15635977 15635977) (.lf 16830232 16938597)))) (.spT (.spC (.spT (.lf 10631561 10631561) (.lf 13125104 13125104)) (.spT (.lf 10615450 10615450) (.lf 13108426 13108426))) (.spC (.spT (.lf 15618646 15618646) (.lf 16813840 16922157)) (.spT (.lf 15601402 15601402) (.lf 16797428 16905745))))) (.spC (.spT (.lf 21880684 21880684) (.lf 26869492 26869492)) (.spT (.lf 21843160 21843160) (.lf 26829677 26829677)))))) = true) :=
  c4_B0a_sub_106
