-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:54.774773+00:00
-- url     : https://prove2.me/submissions/d809df70-17b8-4dd6-b982-da20013cd522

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_65_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61013247 67241191) (.lf 70516439 77846203)) (.spT (.lf 60845810 67039877) (.lf 70482024 77777373))) (.spC (.spT (.lf 60845810 66971047) (.lf 70482024 77708543)) (.spT (.lf 60845810 66936632) (.lf 70482024 77674128)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_65_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60845766 66867809) (.lf 70481973 77605297)) (.spT (.lf 60875490 66862564) (.lf 70516405 77605297))) (.spC (.spT (.lf 60767420 66685075) (.lf 70550837 77570849)) (.spT (.lf 60797106 66679757) (.lf 70585303 77570849)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_65_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60856044 66703244) (.lf 70653729 77604894)) (.spT (.lf 60777373 66623527) (.lf 84689606 84689606))) (.spC (.spT (.lf 60836755 66578181) (.lf 84783950 84783950)) (.spT (.lf 60896195 66601957) (.lf 84884945 84884945)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_65_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60955606 66625620) (.lf 84992069 84992069)) (.spT (.lf 60876520 66545451) (.lf 85104851 85104851))) (.spC (.spT (.lf 60965753 66563688) (.lf 85222859 85222859)) (.spT (.lf 61055102 66616674) (.lf 85345705 85345705)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_65_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61002853 66526848) (.lf 85473032 85473032)) (.spT (.lf 61062455 66585362) (.lf 85604515 85604515))) (.spC (.spT (.lf 61181878 66667717) (.lf 85739859 85739859)) (.spT (.lf 61241626 66726373) (.lf 85878790 85878790)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_65_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61361356 66773938) (.lf 86021061 86021061)) (.spT (.lf 61451329 66862267) (.lf 86166442 86166442))) (.spC (.spT (.lf 61290233 66945034) (.lf 86314723 86314723)) (.spT (.lf 61380057 66998461) (.lf 86465711 86465711)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_65_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 61499205 67080805) (.lf 86619227 86619227)) (.spT (.lf 61589335 67169696) (.lf 86775106 86775106))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_65_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 61709921 67253255) (.lf 61709921 67253255)) (.lf 86933196 86933196)) (.spT (.spC (.lf 62083849 67342450) (.lf 62083849 67342450)) (.lf 87093356 87093356))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_65_p8 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 61920889 67141947) (.lf 87255456 87255456)) (.spT (.spC (.lf 62041946 67225243) (.lf 62041946 67225243)) (.lf 87419376 87419376))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_65_p9 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 62163241 67344312) (.lf 62163241 67344312)) (.lf 87585003 87585003)) (.spT (.spC (.lf 62284772 67427934) (.lf 62284772 67427934)) (.lf 87752233 87752233))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_65 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 61013247 67241191) (.lf 70516439 77846203)) (.spT (.lf 60845810 67039877) (.lf 70482024 77777373))) (.spC (.spT (.lf 60845810 66971047) (.lf 70482024 77708543)) (.spT (.lf 60845810 66936632) (.lf 70482024 77674128)))) (.spC (.spC (.spT (.lf 60845766 66867809) (.lf 70481973 77605297)) (.spT (.lf 60875490 66862564) (.lf 70516405 77605297))) (.spC (.spT (.lf 60767420 66685075) (.lf 70550837 77570849)) (.spT (.lf 60797106 66679757) (.lf 70585303 77570849))))) (.spC (.spC (.spC (.spT (.lf 60856044 66703244) (.lf 70653729 77604894)) (.spT (.lf 60777373 66623527) (.lf 84689606 84689606))) (.spC (.spT (.lf 60836755 66578181) (.lf 84783950 84783950)) (.spT (.lf 60896195 66601957) (.lf 84884945 84884945)))) (.spC (.spC (.spT (.lf 60955606 66625620) (.lf 84992069 84992069)) (.spT (.lf 60876520 66545451) (.lf 85104851 85104851))) (.spC (.spT (.lf 60965753 66563688) (.lf 85222859 85222859)) (.spT (.lf 61055102 66616674) (.lf 85345705 85345705)))))) (.spC (.spC (.spC (.spC (.spT (.lf 61002853 66526848) (.lf 85473032 85473032)) (.spT (.lf 61062455 66585362) (.lf 85604515 85604515))) (.spC (.spT (.lf 61181878 66667717) (.lf 85739859 85739859)) (.spT (.lf 61241626 66726373) (.lf 85878790 85878790)))) (.spC (.spC (.spT (.lf 61361356 66773938) (.lf 86021061 86021061)) (.spT (.lf 61451329 66862267) (.lf 86166442 86166442))) (.spC (.spT (.lf 61290233 66945034) (.lf 86314723 86314723)) (.spT (.lf 61380057 66998461) (.lf 86465711 86465711))))) (.spC (.spC (.spC (.spT (.lf 61499205 67080805) (.lf 86619227 86619227)) (.spT (.lf 61589335 67169696) (.lf 86775106 86775106))) (.spC (.spT (.spC (.lf 61709921 67253255) (.lf 61709921 67253255)) (.lf 86933196 86933196)) (.spT (.spC (.lf 62083849 67342450) (.lf 62083849 67342450)) (.lf 87093356 87093356)))) (.spC (.spC (.spT (.lf 61920889 67141947) (.lf 87255456 87255456)) (.spT (.spC (.lf 62041946 67225243) (.lf 62041946 67225243)) (.lf 87419376 87419376))) (.spC (.spT (.spC (.lf 62163241 67344312) (.lf 62163241 67344312)) (.lf 87585003 87585003)) (.spT (.spC (.lf 62284772 67427934) (.lf 62284772 67427934)) (.lf 87752233 87752233))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B1b_sub_65_p0 c4_B1b_sub_65_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B1b_sub_65_p2 c4_B1b_sub_65_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B1b_sub_65_p4 c4_B1b_sub_65_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B1b_sub_65_p6 c4_B1b_sub_65_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B1b_sub_65_p8 c4_B1b_sub_65_p9))))

private theorem c4_B1b_sub_66_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 108082973 119985740) (.lf 108082973 119985740)) (.lf 154533178 154533178)) (.spT (.spC (.lf 108612273 120376159) (.lf 108612273 120376159)) (.lf 155259788 155259788))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_66_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 109142610 120704700) (.lf 109142610 120704700)) (.lf 156020549 156020549)) (.spT (.spC (.lf 109677099 121161713) (.lf 109677099 121161713)) (.lf 156808108 156808108))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_66_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.lf 109839353 121568510) (.spT (.lf 105584474 105584474) (.lf 110108435 121783776))) (.lf 157616741 157616741)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_66_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105769765 105769765) (.lf 110322436 122017164)) (.spT (.lf 105960792 105960792) (.lf 110647232 122233694))) (.lf 158441951 158441951)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_66_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106157069 106157069) (.lf 110840869 122417732)) (.spT (.lf 106358156 106358156) (.lf 111111609 122634324))) (.lf 159280177 159280177)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_66_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106563658 106563658) (.lf 111383941 122871662)) (.spT (.lf 106773214 106773214) (.lf 111656273 123089528))) (.lf 160128576 160128576)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_66_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106986498 106986498) (.lf 111863045 123324959)) (.spT (.lf 107203211 107203211) (.lf 112191732 123544084))) (.lf 160984869 160984869)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_66_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107423084 107423084) (.lf 112410320 123750025)) (.spT (.lf 107645869 107645869) (.lf 112740615 124025271))) (.lf 161847215 161847215)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_66_p8 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107871341 107871341) (.lf 113070921 124264328)) (.spT (.lf 108099293 108099293) (.lf 113292412 124541191))) (.lf 162714126 162714126)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_66_p9 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108329536 108329536) (.lf 113624648 124805258)) (.spT (.lf 108561897 108561897) (.lf 113847223 125027833))) (.lf 163584390 163584390)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_66_p10 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108796216 108796216) (.lf 114158145 125304948)) (.spT (.lf 109032347 109032347) (.lf 114436715 125583519))) (.lf 164457022 164457022)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_66_p11 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109270157 109270157) (.lf 114716648 125795088)) (.spT (.lf 109509520 109509520) (.lf 114996581 126075022))) (.lf 165331217 165331217)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_66_p12 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109750323 109750323) (.lf 115334487 126376408)) (.spT (.lf 109992460 109992460) (.lf 115672381 126657987))) (.lf 166206318 166206318)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_66_p13 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110235834 110235834) (.lf 115899161 126870991)) (.spT (.lf 110480356 110480356) (.lf 116182256 127154086))) (.lf 167081791 167081791)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_66 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 108082973 119985740) (.lf 108082973 119985740)) (.lf 154533178 154533178)) (.spT (.spC (.lf 108612273 120376159) (.lf 108612273 120376159)) (.lf 155259788 155259788))) (.spC (.spT (.spC (.lf 109142610 120704700) (.lf 109142610 120704700)) (.lf 156020549 156020549)) (.spT (.spC (.lf 109677099 121161713) (.lf 109677099 121161713)) (.lf 156808108 156808108)))) (.spC (.spC (.spT (.spC (.lf 109839353 121568510) (.spT (.lf 105584474 105584474) (.lf 110108435 121783776))) (.lf 157616741 157616741)) (.spT (.spC (.spT (.lf 105769765 105769765) (.lf 110322436 122017164)) (.spT (.lf 105960792 105960792) (.lf 110647232 122233694))) (.lf 158441951 158441951))) (.spC (.spT (.spC (.spT (.lf 106157069 106157069) (.lf 110840869 122417732)) (.spT (.lf 106358156 106358156) (.lf 111111609 122634324))) (.lf 159280177 159280177)) (.spT (.spC (.spT (.lf 106563658 106563658) (.lf 111383941 122871662)) (.spT (.lf 106773214 106773214) (.lf 111656273 123089528))) (.lf 160128576 160128576))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 106986498 106986498) (.lf 111863045 123324959)) (.spT (.lf 107203211 107203211) (.lf 112191732 123544084))) (.lf 160984869 160984869)) (.spT (.spC (.spT (.lf 107423084 107423084) (.lf 112410320 123750025)) (.spT (.lf 107645869 107645869) (.lf 112740615 124025271))) (.lf 161847215 161847215))) (.spC (.spT (.spC (.spT (.lf 107871341 107871341) (.lf 113070921 124264328)) (.spT (.lf 108099293 108099293) (.lf 113292412 124541191))) (.lf 162714126 162714126)) (.spT (.spC (.spT (.lf 108329536 108329536) (.lf 113624648 124805258)) (.spT (.lf 108561897 108561897) (.lf 113847223 125027833))) (.lf 163584390 163584390)))) (.spC (.spC (.spT (.spC (.spT (.lf 108796216 108796216) (.lf 114158145 125304948)) (.spT (.lf 109032347 109032347) (.lf 114436715 125583519))) (.lf 164457022 164457022)) (.spT (.spC (.spT (.lf 109270157 109270157) (.lf 114716648 125795088)) (.spT (.lf 109509520 109509520) (.lf 114996581 126075022))) (.lf 165331217 165331217))) (.spC (.spT (.spC (.spT (.lf 109750323 109750323) (.lf 115334487 126376408)) (.spT (.lf 109992460 109992460) (.lf 115672381 126657987))) (.lf 166206318 166206318)) (.spT (.spC (.spT (.lf 110235834 110235834) (.lf 115899161 126870991)) (.spT (.lf 110480356 110480356) (.lf 116182256 127154086))) (.lf 167081791 167081791)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B1b_sub_66_p0 c4_B1b_sub_66_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B1b_sub_66_p2 c4_B1b_sub_66_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B1b_sub_66_p4 c4_B1b_sub_66_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B1b_sub_66_p6 c4_B1b_sub_66_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B1b_sub_66_p8 c4_B1b_sub_66_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B1b_sub_66_p10 c4_B1b_sub_66_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B1b_sub_66_p12 c4_B1b_sub_66_p13))))

private theorem c4_B1b_sub_67_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 194690559 194690559) (.lf 201166130 228292426)) (.spT (.lf 195816756 195816756) (.lf 202549394 229675691))) (.spC (.lf 275552776 317203802) (.lf 275552776 317203802))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_67_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 196966911 196966911) (.lf 203965839 230824952)) (.spT (.lf 198134575 198134575) (.lf 205466324 232125372))) (.lf 279620977 321147180)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_67_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 199314818 199314818) (.lf 206704517 233373443)) (.spT (.lf 200503838 200503838) (.lf 208123078 234589352))) (.lf 283892217 325174567)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_67_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 201698689 201698689) (.lf 209550007 236002651)) (.spT (.lf 202897076 202897076) (.lf 210988096 237235298))) (.lf 288287243 329310993)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_67_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 204097209 204097209) (.lf 212437112 238557686)) (.spT (.lf 205297685 205297685) (.lf 213686742 239807316))) (.lf 292259162 333398437)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_67_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 206497411 206497411) (.lf 215150378 241135540)) (.spT (.lf 207695532 207695532) (.lf 216628350 242507942))) (.lf 296282395 337281867)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_67_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 208891388 208891388) (.lf 217795470 243773630)) (.spT (.lf 210084469 210084469) (.lf 219293082 245057297))) (.lf 320974137 320974137)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_67_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 211274388 211274388) (.lf 220742347 246392661)) (.spT (.lf 212460858 212460858) (.lf 222037023 247579448))) (.lf 324928148 324928148)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_67 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 194690559 194690559) (.lf 201166130 228292426)) (.spT (.lf 195816756 195816756) (.lf 202549394 229675691))) (.spC (.lf 275552776 317203802) (.lf 275552776 317203802))) (.spT (.spC (.spT (.lf 196966911 196966911) (.lf 203965839 230824952)) (.spT (.lf 198134575 198134575) (.lf 205466324 232125372))) (.lf 279620977 321147180))) (.spC (.spT (.spC (.spT (.lf 199314818 199314818) (.lf 206704517 233373443)) (.spT (.lf 200503838 200503838) (.lf 208123078 234589352))) (.lf 283892217 325174567)) (.spT (.spC (.spT (.lf 201698689 201698689) (.lf 209550007 236002651)) (.spT (.lf 202897076 202897076) (.lf 210988096 237235298))) (.lf 288287243 329310993)))) (.spC (.spC (.spT (.spC (.spT (.lf 204097209 204097209) (.lf 212437112 238557686)) (.spT (.lf 205297685 205297685) (.lf 213686742 239807316))) (.lf 292259162 333398437)) (.spT (.spC (.spT (.lf 206497411 206497411) (.lf 215150378 241135540)) (.spT (.lf 207695532 207695532) (.lf 216628350 242507942))) (.lf 296282395 337281867))) (.spC (.spT (.spC (.spT (.lf 208891388 208891388) (.lf 217795470 243773630)) (.spT (.lf 210084469 210084469) (.lf 219293082 245057297))) (.lf 320974137 320974137)) (.spT (.spC (.spT (.lf 211274388 211274388) (.lf 220742347 246392661)) (.spT (.lf 212460858 212460858) (.lf 222037023 247579448))) (.lf 324928148 324928148))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B1b_sub_67_p0 c4_B1b_sub_67_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B1b_sub_67_p2 c4_B1b_sub_67_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B1b_sub_67_p4 c4_B1b_sub_67_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B1b_sub_67_p6 c4_B1b_sub_67_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 61013247 67241191) (.lf 70516439 77846203)) (.spT (.lf 60845810 67039877) (.lf 70482024 77777373))) (.spC (.spT (.lf 60845810 66971047) (.lf 70482024 77708543)) (.spT (.lf 60845810 66936632) (.lf 70482024 77674128)))) (.spC (.spC (.spT (.lf 60845766 66867809) (.lf 70481973 77605297)) (.spT (.lf 60875490 66862564) (.lf 70516405 77605297))) (.spC (.spT (.lf 60767420 66685075) (.lf 70550837 77570849)) (.spT (.lf 60797106 66679757) (.lf 70585303 77570849))))) (.spC (.spC (.spC (.spT (.lf 60856044 66703244) (.lf 70653729 77604894)) (.spT (.lf 60777373 66623527) (.lf 84689606 84689606))) (.spC (.spT (.lf 60836755 66578181) (.lf 84783950 84783950)) (.spT (.lf 60896195 66601957) (.lf 84884945 84884945)))) (.spC (.spC (.spT (.lf 60955606 66625620) (.lf 84992069 84992069)) (.spT (.lf 60876520 66545451) (.lf 85104851 85104851))) (.spC (.spT (.lf 60965753 66563688) (.lf 85222859 85222859)) (.spT (.lf 61055102 66616674) (.lf 85345705 85345705)))))) (.spC (.spC (.spC (.spC (.spT (.lf 61002853 66526848) (.lf 85473032 85473032)) (.spT (.lf 61062455 66585362) (.lf 85604515 85604515))) (.spC (.spT (.lf 61181878 66667717) (.lf 85739859 85739859)) (.spT (.lf 61241626 66726373) (.lf 85878790 85878790)))) (.spC (.spC (.spT (.lf 61361356 66773938) (.lf 86021061 86021061)) (.spT (.lf 61451329 66862267) (.lf 86166442 86166442))) (.spC (.spT (.lf 61290233 66945034) (.lf 86314723 86314723)) (.spT (.lf 61380057 66998461) (.lf 86465711 86465711))))) (.spC (.spC (.spC (.spT (.lf 61499205 67080805) (.lf 86619227 86619227)) (.spT (.lf 61589335 67169696) (.lf 86775106 86775106))) (.spC (.spT (.spC (.lf 61709921 67253255) (.lf 61709921 67253255)) (.lf 86933196 86933196)) (.spT (.spC (.lf 62083849 67342450) (.lf 62083849 67342450)) (.lf 87093356 87093356)))) (.spC (.spC (.spT (.lf 61920889 67141947) (.lf 87255456 87255456)) (.spT (.spC (.lf 62041946 67225243) (.lf 62041946 67225243)) (.lf 87419376 87419376))) (.spC (.spT (.spC (.lf 62163241 67344312) (.lf 62163241 67344312)) (.lf 87585003 87585003)) (.spT (.spC (.lf 62284772 67427934) (.lf 62284772 67427934)) (.lf 87752233 87752233))))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 108082973 119985740) (.lf 108082973 119985740)) (.lf 154533178 154533178)) (.spT (.spC (.lf 108612273 120376159) (.lf 108612273 120376159)) (.lf 155259788 155259788))) (.spC (.spT (.spC (.lf 109142610 120704700) (.lf 109142610 120704700)) (.lf 156020549 156020549)) (.spT (.spC (.lf 109677099 121161713) (.lf 109677099 121161713)) (.lf 156808108 156808108)))) (.spC (.spC (.spT (.spC (.lf 109839353 121568510) (.spT (.lf 105584474 105584474) (.lf 110108435 121783776))) (.lf 157616741 157616741)) (.spT (.spC (.spT (.lf 105769765 105769765) (.lf 110322436 122017164)) (.spT (.lf 105960792 105960792) (.lf 110647232 122233694))) (.lf 158441951 158441951))) (.spC (.spT (.spC (.spT (.lf 106157069 106157069) (.lf 110840869 122417732)) (.spT (.lf 106358156 106358156) (.lf 111111609 122634324))) (.lf 159280177 159280177)) (.spT (.spC (.spT (.lf 106563658 106563658) (.lf 111383941 122871662)) (.spT (.lf 106773214 106773214) (.lf 111656273 123089528))) (.lf 160128576 160128576))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 106986498 106986498) (.lf 111863045 123324959)) (.spT (.lf 107203211 107203211) (.lf 112191732 123544084))) (.lf 160984869 160984869)) (.spT (.spC (.spT (.lf 107423084 107423084) (.lf 112410320 123750025)) (.spT (.lf 107645869 107645869) (.lf 112740615 124025271))) (.lf 161847215 161847215))) (.spC (.spT (.spC (.spT (.lf 107871341 107871341) (.lf 113070921 124264328)) (.spT (.lf 108099293 108099293) (.lf 113292412 124541191))) (.lf 162714126 162714126)) (.spT (.spC (.spT (.lf 108329536 108329536) (.lf 113624648 124805258)) (.spT (.lf 108561897 108561897) (.lf 113847223 125027833))) (.lf 163584390 163584390)))) (.spC (.spC (.spT (.spC (.spT (.lf 108796216 108796216) (.lf 114158145 125304948)) (.spT (.lf 109032347 109032347) (.lf 114436715 125583519))) (.lf 164457022 164457022)) (.spT (.spC (.spT (.lf 109270157 109270157) (.lf 114716648 125795088)) (.spT (.lf 109509520 109509520) (.lf 114996581 126075022))) (.lf 165331217 165331217))) (.spC (.spT (.spC (.spT (.lf 109750323 109750323) (.lf 115334487 126376408)) (.spT (.lf 109992460 109992460) (.lf 115672381 126657987))) (.lf 166206318 166206318)) (.spT (.spC (.spT (.lf 110235834 110235834) (.lf 115899161 126870991)) (.spT (.lf 110480356 110480356) (.lf 116182256 127154086))) (.lf 167081791 167081791)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 194690559 194690559) (.lf 201166130 228292426)) (.spT (.lf 195816756 195816756) (.lf 202549394 229675691))) (.spC (.lf 275552776 317203802) (.lf 275552776 317203802))) (.spT (.spC (.spT (.lf 196966911 196966911) (.lf 203965839 230824952)) (.spT (.lf 198134575 198134575) (.lf 205466324 232125372))) (.lf 279620977 321147180))) (.spC (.spT (.spC (.spT (.lf 199314818 199314818) (.lf 206704517 233373443)) (.spT (.lf 200503838 200503838) (.lf 208123078 234589352))) (.lf 283892217 325174567)) (.spT (.spC (.spT (.lf 201698689 201698689) (.lf 209550007 236002651)) (.spT (.lf 202897076 202897076) (.lf 210988096 237235298))) (.lf 288287243 329310993)))) (.spC (.spC (.spT (.spC (.spT (.lf 204097209 204097209) (.lf 212437112 238557686)) (.spT (.lf 205297685 205297685) (.lf 213686742 239807316))) (.lf 292259162 333398437)) (.spT (.spC (.spT (.lf 206497411 206497411) (.lf 215150378 241135540)) (.spT (.lf 207695532 207695532) (.lf 216628350 242507942))) (.lf 296282395 337281867))) (.spC (.spT (.spC (.spT (.lf 208891388 208891388) (.lf 217795470 243773630)) (.spT (.lf 210084469 210084469) (.lf 219293082 245057297))) (.lf 320974137 320974137)) (.spT (.spC (.spT (.lf 211274388 211274388) (.lf 220742347 246392661)) (.spT (.lf 212460858 212460858) (.lf 222037023 247579448))) (.lf 324928148 324928148))))) = true) :=
  ⟨c4_B1b_sub_65, c4_B1b_sub_66, c4_B1b_sub_67⟩
