-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:31:38.512909+00:00
-- url     : https://prove2.me/submissions/eed02771-7daf-4eae-9de5-76f8af823fac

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_19_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11831855 11831855) (.lf 13759201 14228718)) (.spT (.lf 11787852 11787852) (.lf 13718871 14181666))) (.spC (.lf 22194039 23037910) (.lf 22194039 23037910))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11744304 11744304) (.lf 13675539 14146772)) (.spT (.lf 11701207 11701207) (.lf 16032340 16032340))) (.spC (.lf 22131612 22930829) (.spT (.lf 20363472 20363472) (.lf 22131612 22930829)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11658553 11658553) (.lf 15991945 15991945)) (.spT (.lf 11616334 11616334) (.lf 15951983 15951983))) (.spC (.spT (.lf 20325338 20325338) (.lf 22091094 22891993)) (.spT (.lf 20287632 20287632) (.lf 22069542 22859665)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 11382132 11758306) (.lf 15912447 15912447)) (.spT (.spC (.lf 11343304 11719748) (.lf 11343304 11719748)) (.lf 15873330 15873330))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p4 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20250349 20250349) (.lf 22026437 22818044)) (.spT (.lf 20213482 20213482) (.lf 21983480 22775087))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p5 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 11304494 11681979) (.lf 11304494 11681979)) (.lf 15834627 15834627)) (.spT (.spC (.lf 11256238 11646939) (.lf 11256238 11630450)) (.lf 15796330 15796330))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p6 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20177025 20177025) (.lf 21953495 22741769)) (.spT (.lf 20140971 20140971) (.lf 21921383 22709657))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p7 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208648063867882523353895927808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10334969 10334969) (.lf 11235515 11609943)) (.spT (.lf 10314722 10314722) (.lf 11213506 11587935))) (.lf 15758433 15758433)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p8 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208648063867882523353895927808, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10294574 10294574) (.lf 11191626 11564169)) (.spT (.lf 10274524 10274524) (.lf 11180643 11542203))) (.lf 15720932 15720932)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p9 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20105314 20105314) (.lf 21880986 22668587)) (.spT (.lf 20070048 20070048) (.lf 21848949 22636551))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p10 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208657735274439440387293577216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10254572 10254572) (.lf 11161026 11524316)) (.spT (.lf 10234718 10234718) (.lf 11139142 11507903))) (.lf 15683819 15683819)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p11 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208657735274439440387293577216, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10214960 10214960) (.lf 11122715 11488097)) (.spT (.lf 10195298 10195298) (.lf 11101086 11466468))) (.lf 15647089 15647089)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p12 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20035167 20035167) (.lf 21816782 22597553)) (.spT (.lf 20000666 20000666) (.lf 21784855 22565626))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p13 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208667406680996357420691226624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10175731 10175731) (.lf 11084786 11445720)) (.spT (.lf 10156258 10156258) (.lf 11063220 11424155))) (.lf 15610736 15610736)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p14 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208667406680996357420691226624, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10136879 10136879) (.lf 11047045 11412510)) (.spT (.lf 10117592 10117592) (.lf 11025532 11385619))) (.lf 15574755 15574755)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_19_p15 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19966538 19966538) (.lf 21746977 22533052)) (.spT (.lf 19932780 19932780) (.lf 21725719 22501165))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_19 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11831855 11831855) (.lf 13759201 14228718)) (.spT (.lf 11787852 11787852) (.lf 13718871 14181666))) (.spC (.lf 22194039 23037910) (.lf 22194039 23037910))) (.spT (.spC (.spT (.lf 11744304 11744304) (.lf 13675539 14146772)) (.spT (.lf 11701207 11701207) (.lf 16032340 16032340))) (.spC (.lf 22131612 22930829) (.spT (.lf 20363472 20363472) (.lf 22131612 22930829))))) (.spC (.spT (.spC (.spT (.lf 11658553 11658553) (.lf 15991945 15991945)) (.spT (.lf 11616334 11616334) (.lf 15951983 15951983))) (.spC (.spT (.lf 20325338 20325338) (.lf 22091094 22891993)) (.spT (.lf 20287632 20287632) (.lf 22069542 22859665)))) (.spT (.spC (.spT (.lf 11382132 11758306) (.lf 15912447 15912447)) (.spT (.spC (.lf 11343304 11719748) (.lf 11343304 11719748)) (.lf 15873330 15873330))) (.spC (.spT (.lf 20250349 20250349) (.lf 22026437 22818044)) (.spT (.lf 20213482 20213482) (.lf 21983480 22775087)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 11304494 11681979) (.lf 11304494 11681979)) (.lf 15834627 15834627)) (.spT (.spC (.lf 11256238 11646939) (.lf 11256238 11630450)) (.lf 15796330 15796330))) (.spC (.spT (.lf 20177025 20177025) (.lf 21953495 22741769)) (.spT (.lf 20140971 20140971) (.lf 21921383 22709657)))) (.spT (.spC (.spT (.spC (.spT (.lf 10334969 10334969) (.lf 11235515 11609943)) (.spT (.lf 10314722 10314722) (.lf 11213506 11587935))) (.lf 15758433 15758433)) (.spT (.spC (.spT (.lf 10294574 10294574) (.lf 11191626 11564169)) (.spT (.lf 10274524 10274524) (.lf 11180643 11542203))) (.lf 15720932 15720932))) (.spC (.spT (.lf 20105314 20105314) (.lf 21880986 22668587)) (.spT (.lf 20070048 20070048) (.lf 21848949 22636551))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10254572 10254572) (.lf 11161026 11524316)) (.spT (.lf 10234718 10234718) (.lf 11139142 11507903))) (.lf 15683819 15683819)) (.spT (.spC (.spT (.lf 10214960 10214960) (.lf 11122715 11488097)) (.spT (.lf 10195298 10195298) (.lf 11101086 11466468))) (.lf 15647089 15647089))) (.spC (.spT (.lf 20035167 20035167) (.lf 21816782 22597553)) (.spT (.lf 20000666 20000666) (.lf 21784855 22565626)))) (.spT (.spC (.spT (.spC (.spT (.lf 10175731 10175731) (.lf 11084786 11445720)) (.spT (.lf 10156258 10156258) (.lf 11063220 11424155))) (.lf 15610736 15610736)) (.spT (.spC (.spT (.lf 10136879 10136879) (.lf 11047045 11412510)) (.spT (.lf 10117592 10117592) (.lf 11025532 11385619))) (.lf 15574755 15574755))) (.spC (.spT (.lf 19966538 19966538) (.lf 21746977 22533052)) (.spT (.lf 19932780 19932780) (.lf 21725719 22501165))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩) (by decide +kernel) c4_B0c_sub_19_p0 c4_B0c_sub_19_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩) (by decide +kernel) c4_B0c_sub_19_p2 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0c_sub_19_p3 c4_B0c_sub_19_p4))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0c_sub_19_p5 c4_B0c_sub_19_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208648063867882523353895927808, 0, true⟩) (by decide +kernel) c4_B0c_sub_19_p7 c4_B0c_sub_19_p8) c4_B0c_sub_19_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208657735274439440387293577216, 0, true⟩) (by decide +kernel) c4_B0c_sub_19_p10 c4_B0c_sub_19_p11) c4_B0c_sub_19_p12) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208667406680996357420691226624, 0, true⟩) (by decide +kernel) c4_B0c_sub_19_p13 c4_B0c_sub_19_p14) c4_B0c_sub_19_p15))))

private theorem c4_B0c_sub_20_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208677078087553274454088876032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10098399 10098399) (.lf 11010016 11368746)) (.spT (.lf 10079296 10079296) (.lf 10988565 11347294))) (.lf 15539140 15539140)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_20_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208677078087553274454088876032, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10060285 10060285) (.lf 10967126 11333696)) (.spT (.lf 10041364 10041364) (.lf 10951077 11312297))) (.lf 15503887 15503887)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_20_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19899383 19899383) (.lf 21684671 22461423)) (.spT (.lf 19866345 19866345) (.lf 21663494 22429658))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_20_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208686749494110191487486525440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10022533 10022533) (.lf 10935048 11287884)) (.spT (.lf 10003791 10003791) (.lf 10913712 11277215))) (.lf 15468989 15468989)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_20_p4 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208686749494110191487486525440, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9985138 9985138) (.lf 10903012 11256084)) (.spT (.lf 9966572 9966572) (.lf 10881738 11234810))) (.lf 15434441 15434441)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_20_p5 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19833659 19833659) (.lf 21631771 22401711)) (.spT (.lf 19801320 19801320) (.lf 21600130 22370070))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_20_p6 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208696420900667108520884174848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9948093 9948093) (.lf 10858908 11216806)) (.spT (.lf 9929701 9929701) (.lf 10842986 11200884))) (.lf 15400240 15400240)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_20_p7 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208696420900667108520884174848, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9911395 9911395) (.lf 10827126 11185228)) (.spT (.lf 9893174 9893174) (.lf 10805959 11164061))) (.lf 15366379 15366379)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_20_p8 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19769323 19769323) (.lf 21568509 22339928)) (.spT (.lf 19737663 19737663) (.lf 21547487 22308395))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_20_p9 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208706092307224025554281824256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9875038 9875038) (.lf 10793726 11143092)) (.spT (.lf 9856986 9856986) (.lf 10777891 11121980))) (.lf 15332854 15332854)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_20_p10 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208706092307224025554281824256, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9839017 9839017) (.lf 10756895 11105432)) (.spT (.lf 9821132 9821132) (.lf 10741099 11089636))) (.lf 15299660 15299660)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_20_p11 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19706336 19706336) (.lf 21509759 22267802)) (.spT (.lf 19675336 19675336) (.lf 21488754 22246796))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_20 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10098399 10098399) (.lf 11010016 11368746)) (.spT (.lf 10079296 10079296) (.lf 10988565 11347294))) (.lf 15539140 15539140)) (.spT (.spC (.spT (.lf 10060285 10060285) (.lf 10967126 11333696)) (.spT (.lf 10041364 10041364) (.lf 10951077 11312297))) (.lf 15503887 15503887))) (.spC (.spT (.lf 19899383 19899383) (.lf 21684671 22461423)) (.spT (.lf 19866345 19866345) (.lf 21663494 22429658)))) (.spT (.spC (.spT (.spC (.spT (.lf 10022533 10022533) (.lf 10935048 11287884)) (.spT (.lf 10003791 10003791) (.lf 10913712 11277215))) (.lf 15468989 15468989)) (.spT (.spC (.spT (.lf 9985138 9985138) (.lf 10903012 11256084)) (.spT (.lf 9966572 9966572) (.lf 10881738 11234810))) (.lf 15434441 15434441))) (.spC (.spT (.lf 19833659 19833659) (.lf 21631771 22401711)) (.spT (.lf 19801320 19801320) (.lf 21600130 22370070))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9948093 9948093) (.lf 10858908 11216806)) (.spT (.lf 9929701 9929701) (.lf 10842986 11200884))) (.lf 15400240 15400240)) (.spT (.spC (.spT (.lf 9911395 9911395) (.lf 10827126 11185228)) (.spT (.lf 9893174 9893174) (.lf 10805959 11164061))) (.lf 15366379 15366379))) (.spC (.spT (.lf 19769323 19769323) (.lf 21568509 22339928)) (.spT (.lf 19737663 19737663) (.lf 21547487 22308395)))) (.spT (.spC (.spT (.spC (.spT (.lf 9875038 9875038) (.lf 10793726 11143092)) (.spT (.lf 9856986 9856986) (.lf 10777891 11121980))) (.lf 15332854 15332854)) (.spT (.spC (.spT (.lf 9839017 9839017) (.lf 10756895 11105432)) (.spT (.lf 9821132 9821132) (.lf 10741099 11089636))) (.lf 15299660 15299660))) (.spC (.spT (.lf 19706336 19706336) (.lf 21509759 22267802)) (.spT (.lf 19675336 19675336) (.lf 21488754 22246796)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208677078087553274454088876032, 0, true⟩) (by decide +kernel) c4_B0c_sub_20_p0 c4_B0c_sub_20_p1) c4_B0c_sub_20_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208686749494110191487486525440, 0, true⟩) (by decide +kernel) c4_B0c_sub_20_p3 c4_B0c_sub_20_p4) c4_B0c_sub_20_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208696420900667108520884174848, 0, true⟩) (by decide +kernel) c4_B0c_sub_20_p6 c4_B0c_sub_20_p7) c4_B0c_sub_20_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208706092307224025554281824256, 0, true⟩) (by decide +kernel) c4_B0c_sub_20_p9 c4_B0c_sub_20_p10) c4_B0c_sub_20_p11)))

private theorem c4_B0c_sub_21_p0 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208715763713780942587679473664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9803329 9803329) (.lf 10720213 11067490)) (.spT (.lf 9785607 9785607) (.lf 10704463 11051740))) (.lf 15266792 15266792)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_21_p1 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208715763713780942587679473664, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9767967 9767967) (.lf 10688796 11036228)) (.spT (.lf 9750408 9750408) (.lf 10667837 11015270))) (.lf 15234247 15234247)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_21_p2 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19644660 19644660) (.lf 21457369 22208607)) (.spT (.lf 19614302 19614302) (.lf 21425968 22177206))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_21_p3 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9732929 9732929) (.lf 10653839 10997979)) (.spT (.lf 9715529 9715529) (.lf 10638164 10982304))) (.lf 15202018 15202018)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_21_p4 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9698209 9698209) (.lf 10617539 10961909)) (.spT (.lf 9680966 9680966) (.lf 10607119 10951489))) (.lf 15170103 15170103)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_21_p5 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19584258 19584258) (.lf 21394603 22155694)) (.spT (.lf 19554524 19554524) (.lf 21373740 22124400))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_21_p6 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9663802 9663802) (.lf 10584462 10931580)) (.spT (.lf 9646716 9646716) (.lf 10574136 10916091))) (.lf 15138497 15138497)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_21_p7 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9629706 9629706) (.lf 10557735 10896780)) (.spT (.lf 9612772 9612772) (.lf 10537094 10876139))) (.lf 15107194 15107194)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_21_p8 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19525094 19525094) (.lf 21346521 22094415)) (.spT (.lf 19495966 19495966) (.lf 21315251 22063146))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_21_p9 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9595915 9595915) (.lf 10521681 10863193)) (.spT (.lf 9579132 9579132) (.lf 10501091 10842603))) (.lf 15076192 15076192)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_21_p10 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9562425 9562425) (.lf 10492740 10831541)) (.spT (.lf 9545792 9545792) (.lf 10477407 10811097))) (.lf 15045487 15045487)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_21_p11 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 19467135 19467135) (.lf 21294441 22033354)) (.spT (.lf 19438597 19438597) (.lf 21273666 22012579))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_21 :
    evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9803329 9803329) (.lf 10720213 11067490)) (.spT (.lf 9785607 9785607) (.lf 10704463 11051740))) (.lf 15266792 15266792)) (.spT (.spC (.spT (.lf 9767967 9767967) (.lf 10688796 11036228)) (.spT (.lf 9750408 9750408) (.lf 10667837 11015270))) (.lf 15234247 15234247))) (.spC (.spT (.lf 19644660 19644660) (.lf 21457369 22208607)) (.spT (.lf 19614302 19614302) (.lf 21425968 22177206)))) (.spT (.spC (.spT (.spC (.spT (.lf 9732929 9732929) (.lf 10653839 10997979)) (.spT (.lf 9715529 9715529) (.lf 10638164 10982304))) (.lf 15202018 15202018)) (.spT (.spC (.spT (.lf 9698209 9698209) (.lf 10617539 10961909)) (.spT (.lf 9680966 9680966) (.lf 10607119 10951489))) (.lf 15170103 15170103))) (.spC (.spT (.lf 19584258 19584258) (.lf 21394603 22155694)) (.spT (.lf 19554524 19554524) (.lf 21373740 22124400))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9663802 9663802) (.lf 10584462 10931580)) (.spT (.lf 9646716 9646716) (.lf 10574136 10916091))) (.lf 15138497 15138497)) (.spT (.spC (.spT (.lf 9629706 9629706) (.lf 10557735 10896780)) (.spT (.lf 9612772 9612772) (.lf 10537094 10876139))) (.lf 15107194 15107194))) (.spC (.spT (.lf 19525094 19525094) (.lf 21346521 22094415)) (.spT (.lf 19495966 19495966) (.lf 21315251 22063146)))) (.spT (.spC (.spT (.spC (.spT (.lf 9595915 9595915) (.lf 10521681 10863193)) (.spT (.lf 9579132 9579132) (.lf 10501091 10842603))) (.lf 15076192 15076192)) (.spT (.spC (.spT (.lf 9562425 9562425) (.lf 10492740 10831541)) (.spT (.lf 9545792 9545792) (.lf 10477407 10811097))) (.lf 15045487 15045487))) (.spC (.spT (.lf 19467135 19467135) (.lf 21294441 22033354)) (.spT (.lf 19438597 19438597) (.lf 21273666 22012579)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208715763713780942587679473664, 0, true⟩) (by decide +kernel) c4_B0c_sub_21_p0 c4_B0c_sub_21_p1) c4_B0c_sub_21_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208725435120337859621077123072, 0, true⟩) (by decide +kernel) c4_B0c_sub_21_p3 c4_B0c_sub_21_p4) c4_B0c_sub_21_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208735106526894776654474772480, 0, true⟩) (by decide +kernel) c4_B0c_sub_21_p6 c4_B0c_sub_21_p7) c4_B0c_sub_21_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208744777933451693687872421888, 0, true⟩) (by decide +kernel) c4_B0c_sub_21_p9 c4_B0c_sub_21_p10) c4_B0c_sub_21_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11831855 11831855) (.lf 13759201 14228718)) (.spT (.lf 11787852 11787852) (.lf 13718871 14181666))) (.spC (.lf 22194039 23037910) (.lf 22194039 23037910))) (.spT (.spC (.spT (.lf 11744304 11744304) (.lf 13675539 14146772)) (.spT (.lf 11701207 11701207) (.lf 16032340 16032340))) (.spC (.lf 22131612 22930829) (.spT (.lf 20363472 20363472) (.lf 22131612 22930829))))) (.spC (.spT (.spC (.spT (.lf 11658553 11658553) (.lf 15991945 15991945)) (.spT (.lf 11616334 11616334) (.lf 15951983 15951983))) (.spC (.spT (.lf 20325338 20325338) (.lf 22091094 22891993)) (.spT (.lf 20287632 20287632) (.lf 22069542 22859665)))) (.spT (.spC (.spT (.lf 11382132 11758306) (.lf 15912447 15912447)) (.spT (.spC (.lf 11343304 11719748) (.lf 11343304 11719748)) (.lf 15873330 15873330))) (.spC (.spT (.lf 20250349 20250349) (.lf 22026437 22818044)) (.spT (.lf 20213482 20213482) (.lf 21983480 22775087)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 11304494 11681979) (.lf 11304494 11681979)) (.lf 15834627 15834627)) (.spT (.spC (.lf 11256238 11646939) (.lf 11256238 11630450)) (.lf 15796330 15796330))) (.spC (.spT (.lf 20177025 20177025) (.lf 21953495 22741769)) (.spT (.lf 20140971 20140971) (.lf 21921383 22709657)))) (.spT (.spC (.spT (.spC (.spT (.lf 10334969 10334969) (.lf 11235515 11609943)) (.spT (.lf 10314722 10314722) (.lf 11213506 11587935))) (.lf 15758433 15758433)) (.spT (.spC (.spT (.lf 10294574 10294574) (.lf 11191626 11564169)) (.spT (.lf 10274524 10274524) (.lf 11180643 11542203))) (.lf 15720932 15720932))) (.spC (.spT (.lf 20105314 20105314) (.lf 21880986 22668587)) (.spT (.lf 20070048 20070048) (.lf 21848949 22636551))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10254572 10254572) (.lf 11161026 11524316)) (.spT (.lf 10234718 10234718) (.lf 11139142 11507903))) (.lf 15683819 15683819)) (.spT (.spC (.spT (.lf 10214960 10214960) (.lf 11122715 11488097)) (.spT (.lf 10195298 10195298) (.lf 11101086 11466468))) (.lf 15647089 15647089))) (.spC (.spT (.lf 20035167 20035167) (.lf 21816782 22597553)) (.spT (.lf 20000666 20000666) (.lf 21784855 22565626)))) (.spT (.spC (.spT (.spC (.spT (.lf 10175731 10175731) (.lf 11084786 11445720)) (.spT (.lf 10156258 10156258) (.lf 11063220 11424155))) (.lf 15610736 15610736)) (.spT (.spC (.spT (.lf 10136879 10136879) (.lf 11047045 11412510)) (.spT (.lf 10117592 10117592) (.lf 11025532 11385619))) (.lf 15574755 15574755))) (.spC (.spT (.lf 19966538 19966538) (.lf 21746977 22533052)) (.spT (.lf 19932780 19932780) (.lf 21725719 22501165))))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10098399 10098399) (.lf 11010016 11368746)) (.spT (.lf 10079296 10079296) (.lf 10988565 11347294))) (.lf 15539140 15539140)) (.spT (.spC (.spT (.lf 10060285 10060285) (.lf 10967126 11333696)) (.spT (.lf 10041364 10041364) (.lf 10951077 11312297))) (.lf 15503887 15503887))) (.spC (.spT (.lf 19899383 19899383) (.lf 21684671 22461423)) (.spT (.lf 19866345 19866345) (.lf 21663494 22429658)))) (.spT (.spC (.spT (.spC (.spT (.lf 10022533 10022533) (.lf 10935048 11287884)) (.spT (.lf 10003791 10003791) (.lf 10913712 11277215))) (.lf 15468989 15468989)) (.spT (.spC (.spT (.lf 9985138 9985138) (.lf 10903012 11256084)) (.spT (.lf 9966572 9966572) (.lf 10881738 11234810))) (.lf 15434441 15434441))) (.spC (.spT (.lf 19833659 19833659) (.lf 21631771 22401711)) (.spT (.lf 19801320 19801320) (.lf 21600130 22370070))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9948093 9948093) (.lf 10858908 11216806)) (.spT (.lf 9929701 9929701) (.lf 10842986 11200884))) (.lf 15400240 15400240)) (.spT (.spC (.spT (.lf 9911395 9911395) (.lf 10827126 11185228)) (.spT (.lf 9893174 9893174) (.lf 10805959 11164061))) (.lf 15366379 15366379))) (.spC (.spT (.lf 19769323 19769323) (.lf 21568509 22339928)) (.spT (.lf 19737663 19737663) (.lf 21547487 22308395)))) (.spT (.spC (.spT (.spC (.spT (.lf 9875038 9875038) (.lf 10793726 11143092)) (.spT (.lf 9856986 9856986) (.lf 10777891 11121980))) (.lf 15332854 15332854)) (.spT (.spC (.spT (.lf 9839017 9839017) (.lf 10756895 11105432)) (.spT (.lf 9821132 9821132) (.lf 10741099 11089636))) (.lf 15299660 15299660))) (.spC (.spT (.lf 19706336 19706336) (.lf 21509759 22267802)) (.spT (.lf 19675336 19675336) (.lf 21488754 22246796)))))) = true) ∧
    (evalC4Tree fn4_B0c_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9803329 9803329) (.lf 10720213 11067490)) (.spT (.lf 9785607 9785607) (.lf 10704463 11051740))) (.lf 15266792 15266792)) (.spT (.spC (.spT (.lf 9767967 9767967) (.lf 10688796 11036228)) (.spT (.lf 9750408 9750408) (.lf 10667837 11015270))) (.lf 15234247 15234247))) (.spC (.spT (.lf 19644660 19644660) (.lf 21457369 22208607)) (.spT (.lf 19614302 19614302) (.lf 21425968 22177206)))) (.spT (.spC (.spT (.spC (.spT (.lf 9732929 9732929) (.lf 10653839 10997979)) (.spT (.lf 9715529 9715529) (.lf 10638164 10982304))) (.lf 15202018 15202018)) (.spT (.spC (.spT (.lf 9698209 9698209) (.lf 10617539 10961909)) (.spT (.lf 9680966 9680966) (.lf 10607119 10951489))) (.lf 15170103 15170103))) (.spC (.spT (.lf 19584258 19584258) (.lf 21394603 22155694)) (.spT (.lf 19554524 19554524) (.lf 21373740 22124400))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9663802 9663802) (.lf 10584462 10931580)) (.spT (.lf 9646716 9646716) (.lf 10574136 10916091))) (.lf 15138497 15138497)) (.spT (.spC (.spT (.lf 9629706 9629706) (.lf 10557735 10896780)) (.spT (.lf 9612772 9612772) (.lf 10537094 10876139))) (.lf 15107194 15107194))) (.spC (.spT (.lf 19525094 19525094) (.lf 21346521 22094415)) (.spT (.lf 19495966 19495966) (.lf 21315251 22063146)))) (.spT (.spC (.spT (.spC (.spT (.lf 9595915 9595915) (.lf 10521681 10863193)) (.spT (.lf 9579132 9579132) (.lf 10501091 10842603))) (.lf 15076192 15076192)) (.spT (.spC (.spT (.lf 9562425 9562425) (.lf 10492740 10831541)) (.spT (.lf 9545792 9545792) (.lf 10477407 10811097))) (.lf 15045487 15045487))) (.spC (.spT (.lf 19467135 19467135) (.lf 21294441 22033354)) (.spT (.lf 19438597 19438597) (.lf 21273666 22012579)))))) = true) :=
  ⟨c4_B0c_sub_19, c4_B0c_sub_20, c4_B0c_sub_21⟩
