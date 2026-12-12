-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P11_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:35:56.715336+00:00
-- url     : https://prove2.me/submissions/afca71c4-c7d0-4d50-b4b9-ef418b61796a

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

private theorem c4_B0a_sub_164_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14521908 14521908) (.lf 17059558 17059558)) (.spT (.lf 14503460 14503460) (.lf 17042156 17042156))) (.spC (.spT (.lf 19597208 19597208) (.lf 20798776 20939607)) (.spT (.lf 19580852 19580852) (.lf 20778475 20919306)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_164_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14485109 14485109) (.lf 17024855 17024855)) (.spT (.lf 14466853 14466853) (.lf 17007654 17007654))) (.spC (.spT (.lf 19564600 19564600) (.lf 20758193 20898990)) (.spT (.lf 19548454 19548454) (.lf 20748062 20888859)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_164_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25934448 25934448) (.lf 31010793 31010793)) (.spT (.lf 25907195 25907195) (.lf 30987739 30987739))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_164_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14448693 14448693) (.lf 16990552 16990552)) (.spT (.lf 14430626 14430626) (.lf 16973549 16973549))) (.spC (.spT (.lf 19532411 19532411) (.lf 20736744 20875109)) (.spT (.lf 19516471 19516471) (.lf 20716513 20854878)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_164_p4 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14412653 14412653) (.lf 16956644 16956644)) (.spT (.lf 14394773 14394773) (.lf 16939836 16939836))) (.spC (.spT (.lf 19500635 19500635) (.lf 20703967 20842297)) (.spT (.lf 19484900 19484900) (.lf 20683758 20822088)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_164_p5 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25880404 25880404) (.lf 30965185 30965185)) (.spT (.lf 25854071 25854071) (.lf 30943125 30943125))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_164_p6 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14376985 14376985) (.lf 16923126 16923126)) (.spT (.lf 14359289 14359289) (.lf 16906511 16906511))) (.spC (.spT (.lf 19469266 19469266) (.lf 20673589 20810777)) (.spT (.lf 19453734 19453734) (.lf 20653410 20790598)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_164_p7 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14341684 14341684) (.lf 16889992 16889992)) (.spT (.lf 14324170 14324170) (.lf 16873569 16873569))) (.spC (.spT (.lf 19438301 19438301) (.lf 20640853 20779233)) (.spT (.lf 19422968 19422968) (.lf 20630774 20769155)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_164_p8 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25828190 25828190) (.lf 30921552 30921552)) (.spT (.lf 25802755 25802755) (.lf 30900461 30900461))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_164_p9 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14306745 14306745) (.lf 16857239 16857239)) (.spT (.lf 14289410 14289410) (.lf 16841004 16841004))) (.spC (.spT (.lf 19407733 19407733) (.lf 20610661 20747864)) (.spT (.lf 19392597 19392597) (.lf 20600597 20737800)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_164_p10 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14272164 14272164) (.lf 16824861 16824861)) (.spT (.lf 14255006 14255006) (.lf 16808811 16808811))) (.spC (.spT (.lf 19377558 19377558) (.lf 20580450 20717604)) (.spT (.lf 19362616 19362616) (.lf 20570406 20707560)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_164_p11 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25777760 25777760) (.lf 30879846 30879846)) (.spT (.lf 25753201 25753201) (.lf 30859702 30859702))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_164 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14521908 14521908) (.lf 17059558 17059558)) (.spT (.lf 14503460 14503460) (.lf 17042156 17042156))) (.spC (.spT (.lf 19597208 19597208) (.lf 20798776 20939607)) (.spT (.lf 19580852 19580852) (.lf 20778475 20919306)))) (.spT (.spC (.spT (.lf 14485109 14485109) (.lf 17024855 17024855)) (.spT (.lf 14466853 14466853) (.lf 17007654 17007654))) (.spC (.spT (.lf 19564600 19564600) (.lf 20758193 20898990)) (.spT (.lf 19548454 19548454) (.lf 20748062 20888859))))) (.spC (.spT (.lf 25934448 25934448) (.lf 31010793 31010793)) (.spT (.lf 25907195 25907195) (.lf 30987739 30987739)))) (.spT (.spC (.spT (.spC (.spT (.lf 14448693 14448693) (.lf 16990552 16990552)) (.spT (.lf 14430626 14430626) (.lf 16973549 16973549))) (.spC (.spT (.lf 19532411 19532411) (.lf 20736744 20875109)) (.spT (.lf 19516471 19516471) (.lf 20716513 20854878)))) (.spT (.spC (.spT (.lf 14412653 14412653) (.lf 16956644 16956644)) (.spT (.lf 14394773 14394773) (.lf 16939836 16939836))) (.spC (.spT (.lf 19500635 19500635) (.lf 20703967 20842297)) (.spT (.lf 19484900 19484900) (.lf 20683758 20822088))))) (.spC (.spT (.lf 25880404 25880404) (.lf 30965185 30965185)) (.spT (.lf 25854071 25854071) (.lf 30943125 30943125))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14376985 14376985) (.lf 16923126 16923126)) (.spT (.lf 14359289 14359289) (.lf 16906511 16906511))) (.spC (.spT (.lf 19469266 19469266) (.lf 20673589 20810777)) (.spT (.lf 19453734 19453734) (.lf 20653410 20790598)))) (.spT (.spC (.spT (.lf 14341684 14341684) (.lf 16889992 16889992)) (.spT (.lf 14324170 14324170) (.lf 16873569 16873569))) (.spC (.spT (.lf 19438301 19438301) (.lf 20640853 20779233)) (.spT (.lf 19422968 19422968) (.lf 20630774 20769155))))) (.spC (.spT (.lf 25828190 25828190) (.lf 30921552 30921552)) (.spT (.lf 25802755 25802755) (.lf 30900461 30900461)))) (.spT (.spC (.spT (.spC (.spT (.lf 14306745 14306745) (.lf 16857239 16857239)) (.spT (.lf 14289410 14289410) (.lf 16841004 16841004))) (.spC (.spT (.lf 19407733 19407733) (.lf 20610661 20747864)) (.spT (.lf 19392597 19392597) (.lf 20600597 20737800)))) (.spT (.spC (.spT (.lf 14272164 14272164) (.lf 16824861 16824861)) (.spT (.lf 14255006 14255006) (.lf 16808811 16808811))) (.spC (.spT (.lf 19377558 19377558) (.lf 20580450 20717604)) (.spT (.lf 19362616 19362616) (.lf 20570406 20707560))))) (.spC (.spT (.lf 25777760 25777760) (.lf 30879846 30879846)) (.spT (.lf 25753201 25753201) (.lf 30859702 30859702)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩) (by decide +kernel) c4_B0a_sub_164_p0 c4_B0a_sub_164_p1) c4_B0a_sub_164_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩) (by decide +kernel) c4_B0a_sub_164_p3 c4_B0a_sub_164_p4) c4_B0a_sub_164_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩) (by decide +kernel) c4_B0a_sub_164_p6 c4_B0a_sub_164_p7) c4_B0a_sub_164_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩) (by decide +kernel) c4_B0a_sub_164_p9 c4_B0a_sub_164_p10) c4_B0a_sub_164_p11)))

private theorem c4_B0a_sub_165_p0 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14237936 14237936) (.lf 16792854 16792854)) (.spT (.lf 14220953 14220953) (.lf 16776987 16776987))) (.spC (.spT (.lf 19347771 19347771) (.lf 20557429 20694634)) (.spT (.lf 19333022 19333022) (.lf 20537383 20674588)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_165_p1 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14204057 14204057) (.lf 16761212 16761212)) (.spT (.lf 14187247 14187247) (.lf 16745527 16745527))) (.spC (.spT (.lf 19318367 19318367) (.lf 20527403 20660898)) (.spT (.lf 19303807 19303807) (.lf 20517395 20640881)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_165_p2 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25729072 25729072) (.lf 30840023 30840023)) (.spT (.lf 25705368 25705368) (.lf 30820803 30820803))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_165_p3 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14170522 14170522) (.lf 16729932 16729932)) (.spT (.lf 14153882 14153882) (.lf 16714426 16714426))) (.spC (.spT (.lf 19289342 19289342) (.lf 20497339 20638367)) (.spT (.lf 19274969 19274969) (.lf 20487345 20628373)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_165_p4 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14137326 14137326) (.lf 16699008 16699008)) (.spT (.lf 14120855 14120855) (.lf 16683679 16683679))) (.spC (.spT (.lf 19260690 19260690) (.lf 20467372 20608322)) (.spT (.lf 19246503 19246503) (.lf 20467372 20598309)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_165_p5 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25682085 25682085) (.lf 30802037 30802037)) (.spT (.lf 25659216 25659216) (.lf 30783721 30783721))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_165_p6 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14104466 14104466) (.lf 16668437 16668437)) (.spT (.lf 14088161 14088161) (.lf 16653282 16653282))) (.spC (.spT (.lf 19232407 19232407) (.lf 20447457 20582246)) (.spT (.lf 19218403 19218403) (.lf 20437459 20562248)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_165_p7 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14071938 14071938) (.lf 16638214 16638214)) (.spT (.lf 14055796 14055796) (.lf 16623231 16623231))) (.spC (.spT (.lf 19204490 19204490) (.lf 20417549 20552293)) (.spT (.lf 19190666 19190666) (.lf 20407565 20542309)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_165_p8 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25636758 25636758) (.lf 30765848 30765848)) (.spT (.lf 25614705 25614705) (.lf 30748415 30748415))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_165_p9 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14039736 14039736) (.lf 16608335 16608335)) (.spT (.lf 14023757 14023757) (.lf 16593523 16593523))) (.spC (.spT (.lf 19176933 19176933) (.lf 20397639 20526127)) (.spT (.lf 19163288 19163288) (.lf 20387674 20516162)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_165_p10 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14007858 14007858) (.lf 16578795 16578795)) (.spT (.lf 13992039 13992039) (.lf 16564151 16564151))) (.spC (.spT (.lf 19149732 19149732) (.lf 20367745 20496194)) (.spT (.lf 19136263 19136263) (.lf 20357800 20486249)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_165_p11 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25593052 25593052) (.lf 30731415 30731415)) (.spT (.lf 25571796 25571796) (.lf 30714844 30714844))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_165 :
    evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14237936 14237936) (.lf 16792854 16792854)) (.spT (.lf 14220953 14220953) (.lf 16776987 16776987))) (.spC (.spT (.lf 19347771 19347771) (.lf 20557429 20694634)) (.spT (.lf 19333022 19333022) (.lf 20537383 20674588)))) (.spT (.spC (.spT (.lf 14204057 14204057) (.lf 16761212 16761212)) (.spT (.lf 14187247 14187247) (.lf 16745527 16745527))) (.spC (.spT (.lf 19318367 19318367) (.lf 20527403 20660898)) (.spT (.lf 19303807 19303807) (.lf 20517395 20640881))))) (.spC (.spT (.lf 25729072 25729072) (.lf 30840023 30840023)) (.spT (.lf 25705368 25705368) (.lf 30820803 30820803)))) (.spT (.spC (.spT (.spC (.spT (.lf 14170522 14170522) (.lf 16729932 16729932)) (.spT (.lf 14153882 14153882) (.lf 16714426 16714426))) (.spC (.spT (.lf 19289342 19289342) (.lf 20497339 20638367)) (.spT (.lf 19274969 19274969) (.lf 20487345 20628373)))) (.spT (.spC (.spT (.lf 14137326 14137326) (.lf 16699008 16699008)) (.spT (.lf 14120855 14120855) (.lf 16683679 16683679))) (.spC (.spT (.lf 19260690 19260690) (.lf 20467372 20608322)) (.spT (.lf 19246503 19246503) (.lf 20467372 20598309))))) (.spC (.spT (.lf 25682085 25682085) (.lf 30802037 30802037)) (.spT (.lf 25659216 25659216) (.lf 30783721 30783721))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14104466 14104466) (.lf 16668437 16668437)) (.spT (.lf 14088161 14088161) (.lf 16653282 16653282))) (.spC (.spT (.lf 19232407 19232407) (.lf 20447457 20582246)) (.spT (.lf 19218403 19218403) (.lf 20437459 20562248)))) (.spT (.spC (.spT (.lf 14071938 14071938) (.lf 16638214 16638214)) (.spT (.lf 14055796 14055796) (.lf 16623231 16623231))) (.spC (.spT (.lf 19204490 19204490) (.lf 20417549 20552293)) (.spT (.lf 19190666 19190666) (.lf 20407565 20542309))))) (.spC (.spT (.lf 25636758 25636758) (.lf 30765848 30765848)) (.spT (.lf 25614705 25614705) (.lf 30748415 30748415)))) (.spT (.spC (.spT (.spC (.spT (.lf 14039736 14039736) (.lf 16608335 16608335)) (.spT (.lf 14023757 14023757) (.lf 16593523 16593523))) (.spC (.spT (.lf 19176933 19176933) (.lf 20397639 20526127)) (.spT (.lf 19163288 19163288) (.lf 20387674 20516162)))) (.spT (.spC (.spT (.lf 14007858 14007858) (.lf 16578795 16578795)) (.spT (.lf 13992039 13992039) (.lf 16564151 16564151))) (.spC (.spT (.lf 19149732 19149732) (.lf 20367745 20496194)) (.spT (.lf 19136263 19136263) (.lf 20357800 20486249))))) (.spC (.spT (.lf 25593052 25593052) (.lf 30731415 30731415)) (.spT (.lf 25571796 25571796) (.lf 30714844 30714844)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩) (by decide +kernel) c4_B0a_sub_165_p0 c4_B0a_sub_165_p1) c4_B0a_sub_165_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩) (by decide +kernel) c4_B0a_sub_165_p3 c4_B0a_sub_165_p4) c4_B0a_sub_165_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩) (by decide +kernel) c4_B0a_sub_165_p6 c4_B0a_sub_165_p7) c4_B0a_sub_165_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩) (by decide +kernel) c4_B0a_sub_165_p9 c4_B0a_sub_165_p10) c4_B0a_sub_165_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14521908 14521908) (.lf 17059558 17059558)) (.spT (.lf 14503460 14503460) (.lf 17042156 17042156))) (.spC (.spT (.lf 19597208 19597208) (.lf 20798776 20939607)) (.spT (.lf 19580852 19580852) (.lf 20778475 20919306)))) (.spT (.spC (.spT (.lf 14485109 14485109) (.lf 17024855 17024855)) (.spT (.lf 14466853 14466853) (.lf 17007654 17007654))) (.spC (.spT (.lf 19564600 19564600) (.lf 20758193 20898990)) (.spT (.lf 19548454 19548454) (.lf 20748062 20888859))))) (.spC (.spT (.lf 25934448 25934448) (.lf 31010793 31010793)) (.spT (.lf 25907195 25907195) (.lf 30987739 30987739)))) (.spT (.spC (.spT (.spC (.spT (.lf 14448693 14448693) (.lf 16990552 16990552)) (.spT (.lf 14430626 14430626) (.lf 16973549 16973549))) (.spC (.spT (.lf 19532411 19532411) (.lf 20736744 20875109)) (.spT (.lf 19516471 19516471) (.lf 20716513 20854878)))) (.spT (.spC (.spT (.lf 14412653 14412653) (.lf 16956644 16956644)) (.spT (.lf 14394773 14394773) (.lf 16939836 16939836))) (.spC (.spT (.lf 19500635 19500635) (.lf 20703967 20842297)) (.spT (.lf 19484900 19484900) (.lf 20683758 20822088))))) (.spC (.spT (.lf 25880404 25880404) (.lf 30965185 30965185)) (.spT (.lf 25854071 25854071) (.lf 30943125 30943125))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14376985 14376985) (.lf 16923126 16923126)) (.spT (.lf 14359289 14359289) (.lf 16906511 16906511))) (.spC (.spT (.lf 19469266 19469266) (.lf 20673589 20810777)) (.spT (.lf 19453734 19453734) (.lf 20653410 20790598)))) (.spT (.spC (.spT (.lf 14341684 14341684) (.lf 16889992 16889992)) (.spT (.lf 14324170 14324170) (.lf 16873569 16873569))) (.spC (.spT (.lf 19438301 19438301) (.lf 20640853 20779233)) (.spT (.lf 19422968 19422968) (.lf 20630774 20769155))))) (.spC (.spT (.lf 25828190 25828190) (.lf 30921552 30921552)) (.spT (.lf 25802755 25802755) (.lf 30900461 30900461)))) (.spT (.spC (.spT (.spC (.spT (.lf 14306745 14306745) (.lf 16857239 16857239)) (.spT (.lf 14289410 14289410) (.lf 16841004 16841004))) (.spC (.spT (.lf 19407733 19407733) (.lf 20610661 20747864)) (.spT (.lf 19392597 19392597) (.lf 20600597 20737800)))) (.spT (.spC (.spT (.lf 14272164 14272164) (.lf 16824861 16824861)) (.spT (.lf 14255006 14255006) (.lf 16808811 16808811))) (.spC (.spT (.lf 19377558 19377558) (.lf 20580450 20717604)) (.spT (.lf 19362616 19362616) (.lf 20570406 20707560))))) (.spC (.spT (.lf 25777760 25777760) (.lf 30879846 30879846)) (.spT (.lf 25753201 25753201) (.lf 30859702 30859702)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14237936 14237936) (.lf 16792854 16792854)) (.spT (.lf 14220953 14220953) (.lf 16776987 16776987))) (.spC (.spT (.lf 19347771 19347771) (.lf 20557429 20694634)) (.spT (.lf 19333022 19333022) (.lf 20537383 20674588)))) (.spT (.spC (.spT (.lf 14204057 14204057) (.lf 16761212 16761212)) (.spT (.lf 14187247 14187247) (.lf 16745527 16745527))) (.spC (.spT (.lf 19318367 19318367) (.lf 20527403 20660898)) (.spT (.lf 19303807 19303807) (.lf 20517395 20640881))))) (.spC (.spT (.lf 25729072 25729072) (.lf 30840023 30840023)) (.spT (.lf 25705368 25705368) (.lf 30820803 30820803)))) (.spT (.spC (.spT (.spC (.spT (.lf 14170522 14170522) (.lf 16729932 16729932)) (.spT (.lf 14153882 14153882) (.lf 16714426 16714426))) (.spC (.spT (.lf 19289342 19289342) (.lf 20497339 20638367)) (.spT (.lf 19274969 19274969) (.lf 20487345 20628373)))) (.spT (.spC (.spT (.lf 14137326 14137326) (.lf 16699008 16699008)) (.spT (.lf 14120855 14120855) (.lf 16683679 16683679))) (.spC (.spT (.lf 19260690 19260690) (.lf 20467372 20608322)) (.spT (.lf 19246503 19246503) (.lf 20467372 20598309))))) (.spC (.spT (.lf 25682085 25682085) (.lf 30802037 30802037)) (.spT (.lf 25659216 25659216) (.lf 30783721 30783721))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14104466 14104466) (.lf 16668437 16668437)) (.spT (.lf 14088161 14088161) (.lf 16653282 16653282))) (.spC (.spT (.lf 19232407 19232407) (.lf 20447457 20582246)) (.spT (.lf 19218403 19218403) (.lf 20437459 20562248)))) (.spT (.spC (.spT (.lf 14071938 14071938) (.lf 16638214 16638214)) (.spT (.lf 14055796 14055796) (.lf 16623231 16623231))) (.spC (.spT (.lf 19204490 19204490) (.lf 20417549 20552293)) (.spT (.lf 19190666 19190666) (.lf 20407565 20542309))))) (.spC (.spT (.lf 25636758 25636758) (.lf 30765848 30765848)) (.spT (.lf 25614705 25614705) (.lf 30748415 30748415)))) (.spT (.spC (.spT (.spC (.spT (.lf 14039736 14039736) (.lf 16608335 16608335)) (.spT (.lf 14023757 14023757) (.lf 16593523 16593523))) (.spC (.spT (.lf 19176933 19176933) (.lf 20397639 20526127)) (.spT (.lf 19163288 19163288) (.lf 20387674 20516162)))) (.spT (.spC (.spT (.lf 14007858 14007858) (.lf 16578795 16578795)) (.spT (.lf 13992039 13992039) (.lf 16564151 16564151))) (.spC (.spT (.lf 19149732 19149732) (.lf 20367745 20496194)) (.spT (.lf 19136263 19136263) (.lf 20357800 20486249))))) (.spC (.spT (.lf 25593052 25593052) (.lf 30731415 30731415)) (.spT (.lf 25571796 25571796) (.lf 30714844 30714844)))))) = true) :=
  ⟨c4_B0a_sub_164, c4_B0a_sub_165⟩
