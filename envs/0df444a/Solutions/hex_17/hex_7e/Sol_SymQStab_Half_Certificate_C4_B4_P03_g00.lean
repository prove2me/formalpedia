-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:51:35.147854+00:00
-- url     : https://prove2.me/submissions/da57368b-f17d-42b6-996e-7ff0edd6c6b1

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_61_p0 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39771082 39771082) (.lf 39285300 49425449)) (.spT (.lf 39644232 39644232) (.lf 39170430 49234000))) (.spC (.spT (.lf 39520618 39520618) (.lf 39055934 49062274)) (.spT (.lf 39400145 39400145) (.lf 38979727 48909861)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_61_p1 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39282723 39282723) (.lf 38903408 48738653)) (.spT (.lf 39168264 39168264) (.lf 38808521 48605812))) (.spC (.spT (.lf 39056684 39056684) (.lf 38714005 48435534)) (.spT (.lf 38947903 38947903) (.lf 38638465 48303339)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_61_p2 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38841843 38841843) (.lf 38562287 48131731)) (.spT (.lf 38738429 38738429) (.lf 38487043 48000055))) (.spC (.spT (.lf 38637589 38637589) (.lf 38411947 47868673)) (.spT (.lf 38539254 38539254) (.lf 38336997 47737510)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_61_p3 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38443357 38443357) (.lf 38262374 47606820)) (.spT (.lf 38349833 38349833) (.lf 38206380 47476168))) (.spC (.spT (.lf 38258622 38258622) (.lf 38131777 47345626)) (.spT (.lf 38169662 38169662) (.lf 38075947 47233966)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_61_p4 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38082895 38082895) (.lf 38023616 47107894)) (.spT (.lf 37998267 37998267) (.lf 37949424 46996606))) (.spC (.spT (.lf 37915724 37915724) (.lf 37893888 46866986)) (.spT (.lf 37835213 37835213) (.lf 37838407 46756023)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_61_p5 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37756683 37756683) (.lf 37783258 46645473)) (.spT (.lf 37680088 37680088) (.lf 37727965 46553319))) (.spC (.spT (.lf 37605379 37605379) (.lf 37672744 46442841)) (.spT (.lf 37532512 37532512) (.lf 37635955 46350867)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_61_p6 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37461442 37461442) (.lf 37580463 46239848)) (.spT (.lf 37392127 37392127) (.lf 37525440 46148143))) (.spC (.spT (.lf 37324526 37324526) (.lf 37488892 46056698)) (.spT (.lf 37258599 37258599) (.lf 37470596 45965217)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_61_p7 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37194308 37194308) (.lf 37415716 45873887)) (.spT (.lf 37131616 37131616) (.lf 37360962 45782630))) (.spC (.spT (.lf 37070487 37070487) (.lf 37324494 45691443)) (.spT (.lf 37010885 37010885) (.lf 37288062 45600363)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_61 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39771082 39771082) (.lf 39285300 49425449)) (.spT (.lf 39644232 39644232) (.lf 39170430 49234000))) (.spC (.spT (.lf 39520618 39520618) (.lf 39055934 49062274)) (.spT (.lf 39400145 39400145) (.lf 38979727 48909861)))) (.spC (.spC (.spT (.lf 39282723 39282723) (.lf 38903408 48738653)) (.spT (.lf 39168264 39168264) (.lf 38808521 48605812))) (.spC (.spT (.lf 39056684 39056684) (.lf 38714005 48435534)) (.spT (.lf 38947903 38947903) (.lf 38638465 48303339))))) (.spC (.spC (.spC (.spT (.lf 38841843 38841843) (.lf 38562287 48131731)) (.spT (.lf 38738429 38738429) (.lf 38487043 48000055))) (.spC (.spT (.lf 38637589 38637589) (.lf 38411947 47868673)) (.spT (.lf 38539254 38539254) (.lf 38336997 47737510)))) (.spC (.spC (.spT (.lf 38443357 38443357) (.lf 38262374 47606820)) (.spT (.lf 38349833 38349833) (.lf 38206380 47476168))) (.spC (.spT (.lf 38258622 38258622) (.lf 38131777 47345626)) (.spT (.lf 38169662 38169662) (.lf 38075947 47233966)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38082895 38082895) (.lf 38023616 47107894)) (.spT (.lf 37998267 37998267) (.lf 37949424 46996606))) (.spC (.spT (.lf 37915724 37915724) (.lf 37893888 46866986)) (.spT (.lf 37835213 37835213) (.lf 37838407 46756023)))) (.spC (.spC (.spT (.lf 37756683 37756683) (.lf 37783258 46645473)) (.spT (.lf 37680088 37680088) (.lf 37727965 46553319))) (.spC (.spT (.lf 37605379 37605379) (.lf 37672744 46442841)) (.spT (.lf 37532512 37532512) (.lf 37635955 46350867))))) (.spC (.spC (.spC (.spT (.lf 37461442 37461442) (.lf 37580463 46239848)) (.spT (.lf 37392127 37392127) (.lf 37525440 46148143))) (.spC (.spT (.lf 37324526 37324526) (.lf 37488892 46056698)) (.spT (.lf 37258599 37258599) (.lf 37470596 45965217)))) (.spC (.spC (.spT (.lf 37194308 37194308) (.lf 37415716 45873887)) (.spT (.lf 37131616 37131616) (.lf 37360962 45782630))) (.spC (.spT (.lf 37070487 37070487) (.lf 37324494 45691443)) (.spT (.lf 37010885 37010885) (.lf 37288062 45600363))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B4_sub_61_p0 c4_B4_sub_61_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B4_sub_61_p2 c4_B4_sub_61_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B4_sub_61_p4 c4_B4_sub_61_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B4_sub_61_p6 c4_B4_sub_61_p7)))

private theorem c4_B4_sub_62_p0 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67739415 83856308) (.lf 78824047 97712097)) (.spT (.lf 66994365 83304816) (.lf 77604332 96339918))) (.spC (.spT (.lf 66216325 82554939) (.lf 76703073 95438659)) (.spT (.lf 65540648 81903722) (.lf 75920388 94655974)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_62_p1 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64728790 81045254) (.lf 74979956 93639543)) (.spT (.lf 64036840 80088592) (.lf 74178421 92838008))) (.spC (.spT (.lf 63355566 79363109) (.lf 73389253 91976887)) (.spT (.lf 62924576 79092312) (.lf 72890007 91620282)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_62_p2 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61958880 77818003) (.lf 72097606 90773041)) (.spT (.lf 61357338 77208804) (.lf 71397629 90038066))) (.spC (.spT (.lf 60879834 76787462) (.lf 70841989 89516881)) (.spT (.lf 60346839 76278694) (.lf 70221777 88896670)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_62_p3 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59938381 75954250) (.lf 69746480 88486821)) (.spT (.lf 59530241 75429365) (.lf 69271553 88011894))) (.spC (.spT (.lf 59164285 74905386) (.lf 69002537 87439049)) (.spT (.lf 59067870 74584090) (.lf 68733521 86934645)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_62_p4 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58823112 74123337) (.lf 68448712 86422715)) (.spT (.lf 58650947 73691881) (.lf 68248375 85955261))) (.spC (.spT (.lf 58422955 73274953) (.lf 67983075 85490661)) (.spT (.lf 58251961 72879594) (.lf 67784100 85059549)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_62_p5 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57817070 72484334) (.lf 67585251 84628559)) (.spT (.lf 57967746 72178346) (.lf 67453378 84298875))) (.spC (.spT (.lf 57535476 71818819) (.lf 67256081 83903897)) (.spT (.lf 57423102 71481184) (.lf 67124722 83542658)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_62_p6 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57313375 71216064) (.lf 66996457 83254490)) (.spT (.lf 57201544 70912741) (.lf 66865732 82927678))) (.spC (.spT (.lf 57089713 70609483) (.lf 66735007 82600930)) (.spT (.lf 56745865 70366602) (.lf 66637346 82340500)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_62_p7 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 56663941 70126242) (.lf 66541141 82082854)) (.spT (.lf 56608659 69878234) (.lf 66476223 81823181))) (.spC (.spT (.lf 56498203 69642122) (.lf 66346513 81563761)) (.spT (.lf 56443029 69459390) (.lf 66281722 81369387)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_62 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 67739415 83856308) (.lf 78824047 97712097)) (.spT (.lf 66994365 83304816) (.lf 77604332 96339918))) (.spC (.spT (.lf 66216325 82554939) (.lf 76703073 95438659)) (.spT (.lf 65540648 81903722) (.lf 75920388 94655974)))) (.spC (.spC (.spT (.lf 64728790 81045254) (.lf 74979956 93639543)) (.spT (.lf 64036840 80088592) (.lf 74178421 92838008))) (.spC (.spT (.lf 63355566 79363109) (.lf 73389253 91976887)) (.spT (.lf 62924576 79092312) (.lf 72890007 91620282))))) (.spC (.spC (.spC (.spT (.lf 61958880 77818003) (.lf 72097606 90773041)) (.spT (.lf 61357338 77208804) (.lf 71397629 90038066))) (.spC (.spT (.lf 60879834 76787462) (.lf 70841989 89516881)) (.spT (.lf 60346839 76278694) (.lf 70221777 88896670)))) (.spC (.spC (.spT (.lf 59938381 75954250) (.lf 69746480 88486821)) (.spT (.lf 59530241 75429365) (.lf 69271553 88011894))) (.spC (.spT (.lf 59164285 74905386) (.lf 69002537 87439049)) (.spT (.lf 59067870 74584090) (.lf 68733521 86934645)))))) (.spC (.spC (.spC (.spC (.spT (.lf 58823112 74123337) (.lf 68448712 86422715)) (.spT (.lf 58650947 73691881) (.lf 68248375 85955261))) (.spC (.spT (.lf 58422955 73274953) (.lf 67983075 85490661)) (.spT (.lf 58251961 72879594) (.lf 67784100 85059549)))) (.spC (.spC (.spT (.lf 57817070 72484334) (.lf 67585251 84628559)) (.spT (.lf 57967746 72178346) (.lf 67453378 84298875))) (.spC (.spT (.lf 57535476 71818819) (.lf 67256081 83903897)) (.spT (.lf 57423102 71481184) (.lf 67124722 83542658))))) (.spC (.spC (.spC (.spT (.lf 57313375 71216064) (.lf 66996457 83254490)) (.spT (.lf 57201544 70912741) (.lf 66865732 82927678))) (.spC (.spT (.lf 57089713 70609483) (.lf 66735007 82600930)) (.spT (.lf 56745865 70366602) (.lf 66637346 82340500)))) (.spC (.spC (.spT (.lf 56663941 70126242) (.lf 66541141 82082854)) (.spT (.lf 56608659 69878234) (.lf 66476223 81823181))) (.spC (.spT (.lf 56498203 69642122) (.lf 66346513 81563761)) (.spT (.lf 56443029 69459390) (.lf 66281722 81369387))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B4_sub_62_p0 c4_B4_sub_62_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) c4_B4_sub_62_p2 c4_B4_sub_62_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B4_sub_62_p4 c4_B4_sub_62_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B4_sub_62_p6 c4_B4_sub_62_p7)))

private theorem c4_B4_sub_63_p0 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 121450419 151396893) (.lf 121450419 151396893)) (.lf 142620675 177581158)) (.spT (.lf 118323594 147831376) (.lf 139589125 174549607))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_63_p1 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 116464446 146082523) (.lf 136765588 171726071)) (.spT (.lf 114435056 144146224) (.lf 134382451 169342934))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_63_p2 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 111951185 141302776) (.lf 132071444 167097980)) (.spT (.lf 110323199 139885353) (.lf 130150871 165305445))) (.spC (.spT (.lf 108831986 138657728) (.lf 128391652 163734223)) (.spT (.lf 107881950 137257725) (.lf 127270872 162115318)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_63_p3 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 107609315 135750305) (.lf 126366902 160431341)) (.spT (.lf 106698089 134491717) (.lf 125874244 159076530))) (.spC (.spT (.lf 106282109 133360232) (.lf 125383502 157849197)) (.spT (.lf 105867754 132172541) (.lf 124894678 156566032)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_63_p4 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 105559999 131212031) (.lf 124531612 155534611)) (.spT (.lf 104868526 130409030) (.lf 124288623 154684151))) (.spC (.spT (.lf 105148459 130092149) (.lf 124046108 153835349)) (.spT (.lf 105045875 129389189) (.lf 123925088 153109226)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_63 :
    evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 121450419 151396893) (.lf 121450419 151396893)) (.lf 142620675 177581158)) (.spT (.lf 118323594 147831376) (.lf 139589125 174549607))) (.spC (.spT (.lf 116464446 146082523) (.lf 136765588 171726071)) (.spT (.lf 114435056 144146224) (.lf 134382451 169342934)))) (.spC (.spC (.spT (.lf 111951185 141302776) (.lf 132071444 167097980)) (.spT (.lf 110323199 139885353) (.lf 130150871 165305445))) (.spC (.spT (.lf 108831986 138657728) (.lf 128391652 163734223)) (.spT (.lf 107881950 137257725) (.lf 127270872 162115318))))) (.spC (.spC (.spC (.spT (.lf 107609315 135750305) (.lf 126366902 160431341)) (.spT (.lf 106698089 134491717) (.lf 125874244 159076530))) (.spC (.spT (.lf 106282109 133360232) (.lf 125383502 157849197)) (.spT (.lf 105867754 132172541) (.lf 124894678 156566032)))) (.spC (.spC (.spT (.lf 105559999 131212031) (.lf 124531612 155534611)) (.spT (.lf 104868526 130409030) (.lf 124288623 154684151))) (.spC (.spT (.lf 105148459 130092149) (.lf 124046108 153835349)) (.spT (.lf 105045875 129389189) (.lf 123925088 153109226)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) c4_B4_sub_63_p0 c4_B4_sub_63_p1) c4_B4_sub_63_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B4_sub_63_p3 c4_B4_sub_63_p4))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39771082 39771082) (.lf 39285300 49425449)) (.spT (.lf 39644232 39644232) (.lf 39170430 49234000))) (.spC (.spT (.lf 39520618 39520618) (.lf 39055934 49062274)) (.spT (.lf 39400145 39400145) (.lf 38979727 48909861)))) (.spC (.spC (.spT (.lf 39282723 39282723) (.lf 38903408 48738653)) (.spT (.lf 39168264 39168264) (.lf 38808521 48605812))) (.spC (.spT (.lf 39056684 39056684) (.lf 38714005 48435534)) (.spT (.lf 38947903 38947903) (.lf 38638465 48303339))))) (.spC (.spC (.spC (.spT (.lf 38841843 38841843) (.lf 38562287 48131731)) (.spT (.lf 38738429 38738429) (.lf 38487043 48000055))) (.spC (.spT (.lf 38637589 38637589) (.lf 38411947 47868673)) (.spT (.lf 38539254 38539254) (.lf 38336997 47737510)))) (.spC (.spC (.spT (.lf 38443357 38443357) (.lf 38262374 47606820)) (.spT (.lf 38349833 38349833) (.lf 38206380 47476168))) (.spC (.spT (.lf 38258622 38258622) (.lf 38131777 47345626)) (.spT (.lf 38169662 38169662) (.lf 38075947 47233966)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38082895 38082895) (.lf 38023616 47107894)) (.spT (.lf 37998267 37998267) (.lf 37949424 46996606))) (.spC (.spT (.lf 37915724 37915724) (.lf 37893888 46866986)) (.spT (.lf 37835213 37835213) (.lf 37838407 46756023)))) (.spC (.spC (.spT (.lf 37756683 37756683) (.lf 37783258 46645473)) (.spT (.lf 37680088 37680088) (.lf 37727965 46553319))) (.spC (.spT (.lf 37605379 37605379) (.lf 37672744 46442841)) (.spT (.lf 37532512 37532512) (.lf 37635955 46350867))))) (.spC (.spC (.spC (.spT (.lf 37461442 37461442) (.lf 37580463 46239848)) (.spT (.lf 37392127 37392127) (.lf 37525440 46148143))) (.spC (.spT (.lf 37324526 37324526) (.lf 37488892 46056698)) (.spT (.lf 37258599 37258599) (.lf 37470596 45965217)))) (.spC (.spC (.spT (.lf 37194308 37194308) (.lf 37415716 45873887)) (.spT (.lf 37131616 37131616) (.lf 37360962 45782630))) (.spC (.spT (.lf 37070487 37070487) (.lf 37324494 45691443)) (.spT (.lf 37010885 37010885) (.lf 37288062 45600363))))))) = true) ∧
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 67739415 83856308) (.lf 78824047 97712097)) (.spT (.lf 66994365 83304816) (.lf 77604332 96339918))) (.spC (.spT (.lf 66216325 82554939) (.lf 76703073 95438659)) (.spT (.lf 65540648 81903722) (.lf 75920388 94655974)))) (.spC (.spC (.spT (.lf 64728790 81045254) (.lf 74979956 93639543)) (.spT (.lf 64036840 80088592) (.lf 74178421 92838008))) (.spC (.spT (.lf 63355566 79363109) (.lf 73389253 91976887)) (.spT (.lf 62924576 79092312) (.lf 72890007 91620282))))) (.spC (.spC (.spC (.spT (.lf 61958880 77818003) (.lf 72097606 90773041)) (.spT (.lf 61357338 77208804) (.lf 71397629 90038066))) (.spC (.spT (.lf 60879834 76787462) (.lf 70841989 89516881)) (.spT (.lf 60346839 76278694) (.lf 70221777 88896670)))) (.spC (.spC (.spT (.lf 59938381 75954250) (.lf 69746480 88486821)) (.spT (.lf 59530241 75429365) (.lf 69271553 88011894))) (.spC (.spT (.lf 59164285 74905386) (.lf 69002537 87439049)) (.spT (.lf 59067870 74584090) (.lf 68733521 86934645)))))) (.spC (.spC (.spC (.spC (.spT (.lf 58823112 74123337) (.lf 68448712 86422715)) (.spT (.lf 58650947 73691881) (.lf 68248375 85955261))) (.spC (.spT (.lf 58422955 73274953) (.lf 67983075 85490661)) (.spT (.lf 58251961 72879594) (.lf 67784100 85059549)))) (.spC (.spC (.spT (.lf 57817070 72484334) (.lf 67585251 84628559)) (.spT (.lf 57967746 72178346) (.lf 67453378 84298875))) (.spC (.spT (.lf 57535476 71818819) (.lf 67256081 83903897)) (.spT (.lf 57423102 71481184) (.lf 67124722 83542658))))) (.spC (.spC (.spC (.spT (.lf 57313375 71216064) (.lf 66996457 83254490)) (.spT (.lf 57201544 70912741) (.lf 66865732 82927678))) (.spC (.spT (.lf 57089713 70609483) (.lf 66735007 82600930)) (.spT (.lf 56745865 70366602) (.lf 66637346 82340500)))) (.spC (.spC (.spT (.lf 56663941 70126242) (.lf 66541141 82082854)) (.spT (.lf 56608659 69878234) (.lf 66476223 81823181))) (.spC (.spT (.lf 56498203 69642122) (.lf 66346513 81563761)) (.spT (.lf 56443029 69459390) (.lf 66281722 81369387))))))) = true) ∧
    (evalC4Tree fn4_B4_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 121450419 151396893) (.lf 121450419 151396893)) (.lf 142620675 177581158)) (.spT (.lf 118323594 147831376) (.lf 139589125 174549607))) (.spC (.spT (.lf 116464446 146082523) (.lf 136765588 171726071)) (.spT (.lf 114435056 144146224) (.lf 134382451 169342934)))) (.spC (.spC (.spT (.lf 111951185 141302776) (.lf 132071444 167097980)) (.spT (.lf 110323199 139885353) (.lf 130150871 165305445))) (.spC (.spT (.lf 108831986 138657728) (.lf 128391652 163734223)) (.spT (.lf 107881950 137257725) (.lf 127270872 162115318))))) (.spC (.spC (.spC (.spT (.lf 107609315 135750305) (.lf 126366902 160431341)) (.spT (.lf 106698089 134491717) (.lf 125874244 159076530))) (.spC (.spT (.lf 106282109 133360232) (.lf 125383502 157849197)) (.spT (.lf 105867754 132172541) (.lf 124894678 156566032)))) (.spC (.spC (.spT (.lf 105559999 131212031) (.lf 124531612 155534611)) (.spT (.lf 104868526 130409030) (.lf 124288623 154684151))) (.spC (.spT (.lf 105148459 130092149) (.lf 124046108 153835349)) (.spT (.lf 105045875 129389189) (.lf 123925088 153109226)))))) = true) :=
  ⟨c4_B4_sub_61, c4_B4_sub_62, c4_B4_sub_63⟩
